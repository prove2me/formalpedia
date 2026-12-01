-- Prove2me | solution 1 for BenchmarkTracking.Verification.lemma_3_3_indep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:51:55.133246+00:00
-- url     : https://prove2.me/submissions/1a70a3a1-7603-418d-ada0-7bcd88623109

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.Indep

/-- countable dense subset of `[0,t]` containing `t` -/
def C (t : ℝ) : Set ℝ := {x | x ∈ Icc 0 t ∧ (x = t ∨ ∃ q : ℚ, (q : ℝ) = x)}

theorem C_countable (t : ℝ) : (C t).Countable := by
  have : C t ⊆ {t} ∪ range ((↑) : ℚ → ℝ) := by
    rintro x ⟨-, hx | ⟨q, rfl⟩⟩
    · left; exact hx
    · right; exact mem_range_self q
  exact ((countable_singleton t).union (countable_range _)).mono this

theorem sSup_image_C {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    sSup (g '' Icc 0 t) = sSup (g '' C t) := by
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : Icc (0:ℝ) t = ∅ := Icc_eq_empty (not_le.mpr ht)
    have h2 : C t = ∅ := by
      ext x; simp only [C, mem_setOf_eq, h1, mem_empty_iff_false, false_and]
    rw [h1, h2]
  have hsub : C t ⊆ Icc 0 t := fun x hx => hx.1
  have htC : t ∈ C t := ⟨⟨ht, le_rfl⟩, Or.inl rfl⟩
  have hbdd : BddAbove (g '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have hbddC : BddAbove (g '' C t) := hbdd.mono (image_mono hsub)
  apply le_antisymm
  · apply csSup_le (Nonempty.image _ (⟨t, ⟨ht, le_rfl⟩⟩ : (Icc (0:ℝ) t).Nonempty))
    rintro b ⟨x, hx, rfl⟩
    rcases hx.2.eq_or_lt with hxt | hxt
    · rw [hxt]; exact le_csSup hbddC (mem_image_of_mem g htC)
    · -- approximate x from the right by rationals in (x, t)
      have hseq : ∀ n : ℕ, ∃ q : ℚ, x < q ∧ (q : ℝ) < min (x + 1 / ((n : ℝ) + 1)) t := by
        intro n
        apply exists_rat_btwn
        apply lt_min _ hxt
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      choose q hq using hseq
      have hqC : ∀ n, (q n : ℝ) ∈ C t := fun n =>
        ⟨⟨by linarith [hx.1, (hq n).1], ((hq n).2.trans_le (min_le_right _ _)).le⟩,
          Or.inr ⟨q n, rfl⟩⟩
      have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
        have hup : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        · intro n; exact (hq n).1.le
        · intro n; exact ((hq n).2.trans_le (min_le_left _ _)).le
      have hlim' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Icc 0 t] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall (fun n => hsub (hqC n)))
      have hg' := ((hg x hx).tendsto).comp hlim'
      exact le_of_tendsto hg' (Eventually.of_forall
        (fun n => le_csSup hbddC (mem_image_of_mem g (hqC n))))
  · exact csSup_le_csSup hbdd (Nonempty.image _ (⟨t, htC⟩ : (C t).Nonempty)) (image_mono hsub)

/-- the regulator along a path, computed as a countable supremum -/
noncomputable def regPath (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  ⨆ i : C t, max (-(a i (w (i : ℝ).toNNReal))) 0

theorem regPath_measurable (a : ℝ → ℝ → ℝ) (ha : ∀ s, Measurable (a s)) (t : ℝ) :
    Measurable (fun w : ℝ≥0 → ℝ => regPath a w t) := by
  haveI : Countable (C t) := (C_countable t).to_subtype
  unfold regPath
  exact Measurable.iSup (fun i => (((ha i).comp (measurable_pi_apply _)).neg).max measurable_const)

theorem skorokhodReg_eq (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ)
    (hc : ContinuousOn (fun s => a s (w s.toNNReal)) (Icc 0 t)) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a s (w s.toNNReal)) t = regPath a w t := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg regPath
  have hc' : ContinuousOn (fun s => max (-(a s (w s.toNNReal))) 0) (Icc 0 t) :=
    ContinuousOn.sup (ContinuousOn.neg hc) continuousOn_const
  rw [sSup_image_C hc', sSup_image']

end BenchmarkTracking.Verification.Indep

namespace BenchmarkTracking.Verification

open Indep

end BenchmarkTracking.Verification

open BenchmarkTracking.Verification BenchmarkTracking.Verification.Indep

theorem solution {d : ℕ} (M : Params d) (ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      IndepFun (fun ω (t : ℝ) => regG M B h t ω) (fun ω (t : ℝ) => procR M ρ B r t ω) Pr := by
  intro r h _ _
  obtain ⟨-, hcont, -, hind⟩ := hB
  have h01 := hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  -- path continuity
  have hpc : ∀ (i : Fin 3) ω, Continuous (fun s : ℝ => B s.toNNReal ω i) := by
    intro i ω
    have h1 : Continuous (fun u : ℝ≥0 => B u ω i) :=
      (PiLp.continuous_apply 2 _ i).comp (hcont ω)
    exact h1.comp continuous_real_toNNReal
  set aG : ℝ → ℝ → ℝ := fun s x => h - M.muB * s - M.sigmaB * x with haG
  set aR : ℝ → ℝ → ℝ := fun s x => r + (M.alpha ^ 2 / 2 - ρ) * s + M.alpha * x with haR
  set ΦG : (ℝ≥0 → ℝ) → (ℝ → ℝ) := fun w t => regPath aG w t with hΦG
  set ΦR : (ℝ≥0 → ℝ) → (ℝ → ℝ) := fun w t =>
    r + (M.alpha ^ 2 / 2 - ρ) * t + M.alpha * w t.toNNReal + regPath aR w t with hΦR
  have hmG : Measurable ΦG := by
    apply measurable_pi_lambda
    intro t
    exact regPath_measurable aG (fun s => by simp only [haG]; fun_prop) t
  have hmR : Measurable ΦR := by
    apply measurable_pi_lambda
    intro t
    exact ((measurable_const.add ((measurable_pi_apply _).const_mul _))).add
      (regPath_measurable aR (fun s => by simp only [haR]; fun_prop) t)
  have eG : (fun ω (t : ℝ) => regG M B h t ω) = ΦG ∘ (fun ω (u : ℝ≥0) => B u ω 0) := by
    funext ω t
    simp only [Function.comp, hΦG, regG, bm]
    exact skorokhodReg_eq aG (fun u => B u ω 0) t (Continuous.continuousOn (by
      simp only [haG]; exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (hpc 0 ω))))
  have eR : (fun ω (t : ℝ) => procR M ρ B r t ω) = ΦR ∘ (fun ω (u : ℝ≥0) => B u ω 1) := by
    funext ω t
    simp only [Function.comp, hΦR, procR, regR, bm]
    congr 1
    exact skorokhodReg_eq aR (fun u => B u ω 1) t (Continuous.continuousOn (by
      simp only [haR]; exact (continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (hpc 1 ω))))
  rw [eG, eR]
  exact h01.comp hmG hmR
