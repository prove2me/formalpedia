-- Prove2me | solution 1 for JHolomorphic.enorm_le_halfPlane_of_tsupport_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T17:46:42.154501+00:00
-- url     : https://prove2.me/submissions/eee210c5-dcf5-4768-bf22-63bd2a561403

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_7f.hex_58.Thm_JHolomorphic_enorm_le_of_hasWeakPartialsOn_ball
import Theorems.hex_37.hex_ea.Thm_JHolomorphic_HasWeakPartialsOn_univ_of_contDiffOn_im_ne_zero
import Theorems.hex_4f.hex_81.Thm_JHolomorphic_eLpNorm_le_of_eq_clm_comp_conj
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable



namespace JHolomorphic

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem enorm_le_halfPlane_of_tsupport_subset_ball_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})) := by
  borelize E
  obtain ⟨C, hC⟩ := enorm_le_of_hasWeakPartialsOn_ball (E := E) p hp
  refine ⟨2 * max C 0, ?_⟩
  intro c ρ hρ ξ hcont hC1 hsupp hms hmt z₀ hz₀
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hHdef
  set q : ℝ≥0∞ := ENNReal.ofReal p with hqdef
  have hq1 : 1 ≤ q := by rw [hqdef]; exact ENNReal.one_le_ofReal.2 (by linarith)
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHm : MeasurableSet H := hHo.measurableSet
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  let cj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  -- compact support of `ξ`
  have hKc : IsCompact (tsupport ξ) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset hsupp)
  -- the even reflection
  set ξr : ℂ → E := fun z => if (0 : ℝ) ≤ z.im then ξ z else ξ (starRingEnd ℂ z) with hξr
  have hξr_up : ∀ z : ℂ, 0 ≤ z.im → ξr z = ξ z := fun z hz => by simp [hξr, hz]
  have hξr_lo : ∀ z : ℂ, z.im < 0 → ξr z = ξ (starRingEnd ℂ z) := fun z hz => by
    simp [hξr, not_le.2 hz]
  have hcont_r : Continuous ξr := by
    refine continuous_if_le continuous_const Complex.continuous_im hcont ?_ ?_
    · refine hcont.comp Complex.continuous_conj.continuousOn ?_
      intro z hz
      simp only [mem_setOf_eq, Complex.conj_im] at hz ⊢
      linarith
    · intro z hz
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
      rw [hz', Complex.conj_ofReal]
  set T : Set ℂ := tsupport ξ ∪ (starRingEnd ℂ) '' tsupport ξ with hTdef
  have hTc : IsCompact T := hKc.union (hKc.image Complex.continuous_conj)
  have hTball : T ⊆ ball (c : ℂ) ρ := by
    rintro w (hw | ⟨v, hv, rfl⟩)
    · exact hsupp hw
    · have := hsupp hv
      rw [mem_ball, dist_eq_norm] at this ⊢
      have e : (starRingEnd ℂ) v - (c : ℂ) = (starRingEnd ℂ) (v - c) := by
        rw [map_sub, Complex.conj_ofReal]
      rwa [e, Complex.norm_conj]
  have hsuppr : tsupport ξr ⊆ T := by
    refine closure_minimal (fun z hz => ?_) hTc.isClosed
    by_contra hT
    rw [mem_union, not_or] at hT
    apply hz
    by_cases h0 : 0 ≤ z.im
    · rw [hξr_up z h0]; exact image_eq_zero_of_notMem_tsupport hT.1
    · rw [hξr_lo z (not_le.1 h0)]
      have : starRingEnd ℂ z ∉ tsupport ξ := fun h => hT.2 ⟨_, h, by simp⟩
      exact image_eq_zero_of_notMem_tsupport this
  have hcs_r : HasCompactSupport ξr := hTc.of_isClosed_subset (isClosed_tsupport _) hsuppr
  -- derivatives
  have hd_up : ∀ z : ℂ, 0 < z.im → fderiv ℝ ξr z = fderiv ℝ ξ z := fun z hz => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hHo.mem_nhds hz] with w hw using hξr_up w (le_of_lt hw)
  have hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ ξ z := fun z hz =>
    ((hC1.contDiffAt (hHo.mem_nhds hz)).differentiableAt (by norm_num))
  have hd_lo : ∀ z : ℂ, z.im < 0 →
      fderiv ℝ ξr z = (fderiv ℝ ξ (starRingEnd ℂ z)).comp cj := fun z hz => by
    have hz' : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have h1 : HasFDerivAt (fun w => ξ (cj w)) ((fderiv ℝ ξ (cj z)).comp cj) z :=
      (hdiff _ hz').hasFDerivAt.comp z cj.hasFDerivAt
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans h1.fderiv
    filter_upwards [hLo.mem_nhds hz] with w hw using hξr_lo w hw
  have hcd : ContDiffOn ℝ 1 ξr {z : ℂ | z.im ≠ 0} := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
    · have hz' : 0 < (starRingEnd ℂ z).im := by simp; linarith
      have h1 : ContDiffAt ℝ 1 (fun w => ξ (cj w)) z :=
        (hC1.contDiffAt (hHo.mem_nhds hz')).comp z cj.contDiff.contDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hLo.mem_nhds h] with w hw using hξr_lo w hw
    · refine (hC1.contDiffAt (hHo.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds h] with w hw using hξr_up w (le_of_lt hw)
  set Ss : ℂ → E := fun z => fderiv ℝ ξr z 1 with hSs
  set St : ℂ → E := fun z => fderiv ℝ ξr z Complex.I with hSt
  have hSsm : Measurable Ss := measurable_fderiv_apply_const ℝ ξr 1
  have hStm : Measurable St := measurable_fderiv_apply_const ℝ ξr Complex.I
  have hgs : Measurable fun z => fderiv ℝ ξ z 1 := measurable_fderiv_apply_const ℝ ξ 1
  have hgt : Measurable fun z => fderiv ℝ ξ z Complex.I :=
    measurable_fderiv_apply_const ℝ ξ Complex.I
  have bS := eLpNorm_le_of_eq_clm_comp_conj (f := Ss) (g := fun z => fderiv ℝ ξ z 1)
    (ContinuousLinearMap.id ℝ E) hq1
    hSsm.aestronglyMeasurable hgs.aestronglyMeasurable
    (fun z hz => by simp only [hSs, hd_up z hz])
    (fun z hz => by simp [hSs, hd_lo z hz, cj])
  have bT := eLpNorm_le_of_eq_clm_comp_conj (f := St) (g := fun z => fderiv ℝ ξ z Complex.I)
    (-ContinuousLinearMap.id ℝ E) hq1 hStm.aestronglyMeasurable hgt.aestronglyMeasurable
    (fun z hz => by simp only [hSt, hd_up z hz])
    (fun z hz => by simp [hSt, hd_lo z hz, cj])
  have hA1 : (1 : ℝ≥0∞) + ‖ContinuousLinearMap.id ℝ E‖ₑ ≤ 2 := by
    rw [← ofReal_norm]
    calc (1 : ℝ≥0∞) + ENNReal.ofReal ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 + ENNReal.ofReal 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 2 := by rw [ENNReal.ofReal_one]; norm_num
  have hA2 : (1 : ℝ≥0∞) + ‖-ContinuousLinearMap.id ℝ E‖ₑ ≤ 2 := by rwa [enorm_neg]
  have mS : MemLp Ss q volume :=
    ⟨hSsm.aestronglyMeasurable, lt_of_le_of_lt bS (ENNReal.mul_lt_top (by
      exact lt_of_le_of_lt hA1 (by norm_num)) hms.2)⟩
  have mT : MemLp St q volume :=
    ⟨hStm.aestronglyMeasurable, lt_of_le_of_lt bT (ENNReal.mul_lt_top (by
      exact lt_of_le_of_lt hA2 (by norm_num)) hmt.2)⟩
  have iS : Integrable Ss := by
    have hK := (hcs_r.fderiv (𝕜 := ℝ)).isCompact
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (fderiv ℝ ξr)) ?_).1 ?_
    · intro z hz
      refine subset_tsupport _ fun h => hz ?_
      simp [hSs, h]
    · haveI : IsFiniteMeasure (volume.restrict (tsupport (fderiv ℝ ξr))) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact (mS.restrict _).integrable hq1
  have iT : Integrable St := by
    have hK := (hcs_r.fderiv (𝕜 := ℝ)).isCompact
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (fderiv ℝ ξr)) ?_).1 ?_
    · intro z hz
      refine subset_tsupport _ fun h => hz ?_
      simp [hSt, h]
    · haveI : IsFiniteMeasure (volume.restrict (tsupport (fderiv ℝ ξr))) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact (mT.restrict _).integrable hq1
  have hW := HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero hcont_r hcs_r hcd iS iT
  have hWb : HasWeakPartialsOn (ball (c : ℂ) ρ) ξr Ss St :=
    fun φ h1 h2 _ => hW φ h1 h2 (subset_univ _)
  have key := hC c ρ hρ ξr Ss St hcont_r (hsuppr.trans hTball) hWb (mS.restrict _)
    (mT.restrict _) z₀
  rw [hξr_up z₀ hz₀] at key
  have lS : eLpNorm Ss q (volume.restrict (ball (c : ℂ) ρ)) ≤
      2 * eLpNorm (fun z => fderiv ℝ ξ z 1) q (volume.restrict H) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (bS.trans (by gcongr))
  have lT : eLpNorm St q (volume.restrict (ball (c : ℂ) ρ)) ≤
      2 * eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q (volume.restrict H) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (bT.trans (by gcongr))
  have hs0 : 0 ≤ ρ ^ (1 - 2 / p) := Real.rpow_nonneg hρ.le _
  have hfac : ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) * 2 ≤
      ENNReal.ofReal (2 * max C 0 * ρ ^ (1 - 2 / p)) := by
    calc ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) * 2
        ≤ ENNReal.ofReal (max C 0 * ρ ^ (1 - 2 / p)) * ENNReal.ofReal 2 := by
          rw [ENNReal.ofReal_ofNat]
          gcongr ?_ * _
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hs0)]; ring_nf
  calc ‖ξ z₀‖ₑ ≤ _ := key
    _ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
          (2 * eLpNorm (fun z => fderiv ℝ ξ z 1) q (volume.restrict H) +
            2 * eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q (volume.restrict H)) := by
          gcongr
    _ = ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) * 2 *
          (eLpNorm (fun z => fderiv ℝ ξ z 1) q (volume.restrict H) +
            eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q (volume.restrict H)) := by
          rw [mul_add, mul_add, mul_assoc, mul_assoc]
    _ ≤ _ := by gcongr

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})) :=
  JHolomorphic.enorm_le_halfPlane_of_tsupport_subset_ball_aux p hp
