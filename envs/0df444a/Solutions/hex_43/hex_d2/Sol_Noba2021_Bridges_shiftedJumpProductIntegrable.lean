-- Prove2me | solution 1 for Noba2021.Bridges.shiftedJumpProductIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:33:31.143954+00:00
-- url     : https://prove2.me/submissions/ac903616-3d45-4f4e-a74e-8a249f1ed6b2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
import Theorems.hex_5e.hex_6a.Thm_Noba2021_Bridges_compactTaylorFromDensity
import Theorems.hex_ce.hex_ce.Thm_Noba2021_Bridges_largeJumpCutoffFirstMoment
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) [SFinite M.ν]
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, s∈Ioc ε (2*ε)) :
    Integrable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) (μ.prod M.ν) := by
  let η := min (ε/2) 1
  let A := {z : ℝ | |z|<η}
  let K := Icc (ε/2) (x+2*ε+1)
  have he : 0 < η := lt_min (by positivity) zero_lt_one
  have he₁ : η ≤ 1 := min_le_right _ _
  have he₂ : η ≤ ε/2 := min_le_left _ _
  have hA : MeasurableSet A := measurableSet_lt measurable_abs measurable_const
  have hν : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have hzη : IntegrableOn (fun z : ℝ => |z|) Aᶜ M.ν := by
    have H := (Noba2021.Bridges.largeJumpCutoffFirstMoment M.ν hν hBig η he).abs
    have heq : Aᶜ={z : ℝ | η≤|z|} := by ext z; simp [A,not_lt]
    rwa [heq]
  have hK : K ⊆ Ioi 0 := fun _ h => (by positivity : 0<ε/2).trans_le h.1
  obtain ⟨B,hB,hBD⟩ := Noba2021.Bridges.compactLocalDensityBound d (Ioi 0) K isCompact_Icc hK hw₁.2.1.2.1
  have hK₁ (s : ℝ) (hs : s∈Ioc ε (2*ε)) : x+s∈K := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hLip (s z : ℝ) : |w (x+s+z)-w (x+s)| ≤ (L:ℝ)*|z| := by
    simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hw.norm_sub_le (x+s+z) (x+s)
  have hLinear (s : ℝ) (hs : s∈Ioc ε (2*ε)) (z : ℝ) :
      |jumpIntegrand w d (x+s) z|≤((L:ℝ)+B)*|z| := by
    unfold jumpIntegrand
    split_ifs with h
    · have hJ := abs_sub (w (x+s+z)-w (x+s)) (d (x+s)*z)
      rw [abs_mul] at hJ
      exact hJ.trans ((add_le_add (hLip s z)
        (mul_le_mul_of_nonneg_right (hBD _ (hK₁ s hs)) (abs_nonneg z))).trans_eq (by ring))
    · rw [sub_zero]
      exact (hLip s z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (abs_nonneg z))
  have hJm : Measurable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) := by
    let j (p : ℝ × ℝ) := x+p.1
    have hj : Measurable j := measurable_const.add measurable_fst
    have hz : Measurable (fun p : ℝ × ℝ => if |p.2|<1 then d (j p)*p.2 else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd.abs measurable_const)
        ((hw₁.2.1.1.comp hj).mul measurable_snd) measurable_const
    exact ((hw.continuous.measurable.comp (hj.add measurable_snd)).sub
      (hw.continuous.measurable.comp hj)).sub hz
  have hDom (g : ℝ → ℝ) (hg : Integrable g M.ν)
      (hb : ∀ s∈Ioc ε (2*ε), ∀ z, |jumpIntegrand w d (x+s) z| ≤ g z) :
      Integrable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) (μ.prod M.ν) := by
    apply (hg.comp_snd μ).mono' hJm.aestronglyMeasurable
    have H : ∀ᵐ z ∂μ.prod M.ν, z.1∈Ioc ε (2*ε) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
        (hμ.mono (fun _ h => Eventually.of_forall (fun _ => h)))
    filter_upwards [H] with z hz
    rw [Real.norm_eq_abs]
    exact hb z.1 hz z.2
  by_cases hv : BV M
  · have hb : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | |z|<1} M.ν :=
      ⟨measurable_abs.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hv.2⟩
    have ha : IntegrableOn (fun z : ℝ => |z|) A M.ν :=
      hb.mono_set (fun z hz => (show |z|<η from hz).trans_le he₁)
    have hi : Integrable (fun z : ℝ => |z|) M.ν := by
      simpa only [union_compl_self,integrableOn_univ] using ha.union hzη
    exact hDom _ (hi.const_mul ((L:ℝ)+B)) hLinear
  · obtain ⟨C,hC,hT⟩ := Noba2021.Bridges.compactTaylorFromDensity w d e (hw₂ hv) (ε/2) (x+2*ε+1) (by positivity)
    have hQ : IntegrableOn (fun z : ℝ => z^2) A M.ν :=
      (Noba2021.Bridges.restrictedLevyMeasureCutoff M.ν hν η he₁).2.2
    let g (z : ℝ) := A.indicator (fun z => C*z^2) z + Aᶜ.indicator (fun z => ((L:ℝ)+B)*|z|) z
    have hg : Integrable g M.ν := ((integrable_indicator_iff hA).mpr (hQ.const_mul C)).add
      ((integrable_indicator_iff hA.compl).mpr (hzη.const_mul ((L:ℝ)+B)))
    apply hDom g hg
    intro s hs z
    by_cases hz : z∈A
    · have hb' : |z|<η := hz
      have hk : x+s+z∈K := by
        obtain ⟨h₁,h₂⟩ := abs_lt.mp hb'
        exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
      have H := hT (x+s) (hK₁ s hs) (x+s+z) hk
      have hz₁ := hb'.trans_le he₁
      simpa [g,hz,jumpIntegrand,hz₁] using H
    · simpa [g,hz] using hLinear s hs z
