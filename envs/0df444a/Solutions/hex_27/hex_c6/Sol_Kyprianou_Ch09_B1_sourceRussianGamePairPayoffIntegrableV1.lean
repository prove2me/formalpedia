-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGamePairPayoffIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:25:49.933948+00:00
-- url     : https://prove2.me/submissions/d773f2a7-0bf4-4159-97cc-f8f16d6a8f10

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
open Kyprianou.Ch09.B1

/-- The actual payoff for possibly infinite stopping times is integrable
under the common discounted envelope. Ties created only by a deterministic
cutoff approach a zero terminal payoff. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (q x δ : ℝ) (τ σ : Ω → WithTop ℝ≥0)
    (D : Ω → ℝ) (hD : Integrable D P) :
    let L := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ) + max x (pathSupAt X t w))
    let H := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) *
      (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (X t w))
    let clip := fun (ρ : Ω → WithTop ℝ≥0) (n : ℕ) w => min (ρ w) (↑(n : ℝ≥0) : WithTop ℝ≥0)
    let R := fun n => russianGameGain X q x δ (clip τ n) (clip σ n)
    (∀ᵐ w ∂P, (∀ t, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ D w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0)) →
    (∀ n, AEStronglyMeasurable (R n) P) →
    Integrable (russianGameGain X q x δ τ σ) P := by
  intro L H clip R hBound hMeas
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (𝓝 (russianGameGain X q x δ τ σ w)) := by
    filter_upwards [hBound] with w hw
    by_cases h : τ w ≤ σ w
    · by_cases hτ : τ w = ⊤
      · have hσ : σ w = ⊤ := top_le_iff.mp (hτ ▸ h)
        have hh : (fun n : ℕ => R n w) = fun n : ℕ => L (n : ℝ≥0) w := by
          funext n
          unfold R clip russianGameGain russianGain L
          simp only [hτ,hσ,min_eq_right le_top,le_rfl,if_true]
        have hz : russianGameGain X q x δ τ σ w = 0 := by
          unfold russianGameGain
          rw [if_pos h]
          simp [russianGain,hτ]
        rw [hh,hz]
        simpa only [Function.comp_def] using
          hw.2.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
      · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hτ
        obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n,fun m hm => ?_⟩)
        have hb : t ≤ (m : ℝ≥0) := by exact_mod_cast hn.trans (Nat.cast_le.mpr hm)
        have ht' : τ w ≤ (↑(m : ℝ≥0) : WithTop ℝ≥0) := ht ▸ WithTop.coe_le_coe.mpr hb
        have hclip : clip τ m w = τ w := min_eq_left ht'
        have hab : clip τ m w ≤ clip σ m w := min_le_min h le_rfl
        dsimp only [R]
        unfold russianGameGain
        rw [if_pos h, if_pos hab]
        unfold russianGain
        rw [hclip]
    · have hστ := lt_of_not_ge h
      have hσ : σ w ≠ ⊤ := ne_top_of_lt hστ
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hσ
      obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n,fun m hm => ?_⟩)
      have hb : t < (m : ℝ≥0) := by exact_mod_cast hn.trans_le (Nat.cast_le.mpr hm)
      have ht' : σ w < (↑(m : ℝ≥0) : WithTop ℝ≥0) := ht ▸ WithTop.coe_lt_coe.mpr hb
      have hclip : clip σ m w = σ w := min_eq_left ht'.le
      have hlt : clip σ m w < clip τ m w := by
        rw [hclip]
        exact lt_min hστ ht'
      dsimp only [R]
      unfold russianGameGain
      rw [if_neg h, if_neg (not_le_of_gt hlt),hclip]
  refine Integrable.mono' hD (aestronglyMeasurable_of_tendsto_ae _ hMeas hLim) ?_
  filter_upwards [hBound] with w hw
  have hD0 : 0 ≤ D w := ((hw.1 0).1).trans ((hw.1 0).2.1.trans (hw.1 0).2.2)
  unfold russianGameGain
  split
  · unfold russianGain
    split
    · simpa using hD0
    · rename_i t _
      change ‖L t w‖ ≤ D w
      rw [Real.norm_of_nonneg (hw.1 t).1]
      exact (hw.1 t).2.1.trans (hw.1 t).2.2
  · split
    · simpa using hD0
    · rename_i t _
      change ‖H t w‖ ≤ D w
      rw [Real.norm_of_nonneg ((hw.1 t).1.trans (hw.1 t).2.1)]
      exact (hw.1 t).2.2
