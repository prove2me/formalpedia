-- Prove2me | solution 1 for VariationalBOED.marginal_bound_ge_eig
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:21:04.190286+00:00
-- url     : https://prove2.me/submissions/bcff064a-79d9-4995-bc62-5db537f81b48

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (qm : Y → ℝ) (hqm : IsValidMarginalApprox nuT nuY p lik qm)
    (hEIG : Integrable (eigIntegrand nuT p lik) (jointLaw nuT nuY p lik))
    (hU : Integrable (margIntegrand lik qm) (jointLaw nuT nuY p lik)) :
    klDiv (densMeasure nuY (marginal nuT p lik)) (densMeasure nuY qm) ≠ ⊤ ∧
    margBound nuT nuY p lik qm - eig nuT nuY p lik =
      (klDiv (densMeasure nuY (marginal nuT p lik)) (densMeasure nuY qm)).toReal ∧
    eig nuT nuY p lik ≤ margBound nuT nuY p lik qm ∧
    (margBound nuT nuY p lik qm = eig nuT nuY p lik ↔ qm =ᵐ[nuY] marginal nuT p lik) := by
  classical
  let j (z : Th × Y) := p z.1 * lik z.1 z.2
  let m := marginal nuT p lik
  let J := jointLaw nuT nuY p lik
  let M := densMeasure nuY m
  have hj : Measurable j := (hM.1.1.comp measurable_fst).mul hM.2.1
  have j0 (z) : 0 ≤ j z := mul_nonneg (hM.1.2.1 _) (hM.2.2.1 _ _)
  have hm : Measurable m := hj.stronglyMeasurable.integral_prod_left'.measurable
  have m0 (y) : 0 ≤ m y := integral_nonneg fun θ => j0 (θ,y)
  have jmass (θ) : (∫ y, j (θ,y) ∂nuY) = p θ := by
    simp [j, integral_const_mul, hM.2.2.2 θ]
  have ji : Integrable j (nuT.prod nuY) := by
    apply (integrable_prod_iff hj.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun θ => (Integrable.of_integral_ne_zero (by rw [hM.2.2.2 θ]; norm_num)).const_mul (p θ)
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (j0 _), jmass]
      exact Integrable.of_integral_ne_zero (by rw [hM.1.2.2]; norm_num)
  have mi : Integrable m nuY := ji.integral_prod_right
  have mone : (∫ y, m y ∂nuY) = 1 := by
    change (∫ y, ∫ θ, j (θ,y) ∂nuT ∂nuY) = 1
    rw [← integral_prod_symm _ ji, integral_prod _ ji]
    simpa only [jmass] using hM.1.2.2
  have proj : J.map Prod.snd = M := by
    apply Measure.ext_of_lintegral
    intro g hg
    change (∫⁻ y, g y ∂(jointLaw nuT nuY p lik).map Prod.snd) = _
    rw [lintegral_map hg measurable_snd]
    change (∫⁻ z, g z.2 ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))) =
      ∫⁻ y, g y ∂nuY.withDensity (fun y => ENNReal.ofReal (m y))
    have hg2 : Measurable (fun z : Th × Y => g z.2) := hg.comp measurable_snd
    rw [lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg2,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg,
      lintegral_prod_symm _ ((hj.ennreal_ofReal.mul hg2).aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [ji.prod_left_ae] with y hy
    simp only [Pi.mul_apply]
    have hsect : Measurable (fun θ => ENNReal.ofReal (j (θ,y))) := hj.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hsect,
      ← ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun θ => j0 (θ,y))]
    rfl
  have mpos : ∀ᵐ y ∂M, 0 < m y := (ae_withDensity_iff hm.ennreal_ofReal).2
    (ae_of_all _ fun y hy => by simpa using (pos_iff_ne_zero.mpr hy))
  have both : ∀ᵐ z ∂J, 0 < lik z.1 z.2 ∧ 0 < m z.2 := by
    have hl : ∀ᵐ z ∂J, 0 < lik z.1 z.2 := by
      apply (ae_withDensity_iff hj.ennreal_ofReal).2
      exact ae_of_all _ fun z hz => lt_of_le_of_ne (hM.2.2.1 _ _) (fun e => hz (by simp [j, ← e]))
    exact hl.and (ae_of_ae_map measurable_snd.aemeasurable (proj.symm ▸ mpos))
  let Q := densMeasure nuY qm
  let r (y : Y) := m y / qm y
  have hr : Measurable r := hm.div hqm.1.1
  have r0 y : 0 ≤ r y := div_nonneg (m0 y) (hqm.1.2.1 y)
  have factor : M = Q.withDensity (fun y => ENNReal.ofReal (r y)) := by
    unfold Q M densMeasure
    rw [← withDensity_mul nuY hqm.1.1.ennreal_ofReal hr.ennreal_ofReal]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hqm.1.2.1 _)]
    congr 1
    by_cases h : qm y = 0
    · have := (hqm.2 y).mpr
      have : m y = 0 := by by_contra! hh; exact (ne_of_gt (this (lt_of_le_of_ne (m0 _) (Ne.symm hh)))) h
      simp [this, h]
    · unfold r
      field_simp
  have prob (d : Y → ℝ) (hi : Integrable d nuY) (hd : ∀ y, 0 ≤ d y)
      (hone : (∫ y, d y ∂nuY) = 1) : IsProbabilityMeasure (densMeasure nuY d) := by
    constructor
    simp [densMeasure, withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hd), hone]
  letI : IsProbabilityMeasure M := prob _ mi m0 mone
  letI : IsProbabilityMeasure Q := prob _ (Integrable.of_integral_ne_zero (by rw [hqm.1.2.2]; norm_num)) hqm.1.2.1 hqm.1.2.2
  have ac : M ≪ Q := factor ▸ withDensity_absolutelyContinuous _ _
  have rn : M.rnDeriv Q =ᵐ[Q] fun y => ENNReal.ofReal (r y) := by
    rw [factor]; exact Measure.rnDeriv_withDensity _ hr.ennreal_ofReal
  have ll : llr M Q =ᵐ[M] fun y => Real.log (r y) := by
    filter_upwards [ac.ae_le rn] with y hy
    simp [llr, hy, ENNReal.toReal_ofReal (r0 y)]
  have delta : (margIntegrand lik qm - eigIntegrand nuT p lik) =ᵐ[J] fun z => Real.log (r z.2) := by
    filter_upwards [both] with z hz
    have hqpos := (hqm.2 z.2).2 hz.2
    change Real.log (lik z.1 z.2 / qm z.2) - Real.log (lik z.1 z.2 / m z.2) = Real.log (m z.2 / qm z.2)
    rw [
      Real.log_div hz.1.ne' hqpos.ne', Real.log_div hz.1.ne' hz.2.ne', Real.log_div hz.2.ne' hqpos.ne']
    <;> ring
  have hlog : Measurable (fun y => Real.log (r y)) := Real.measurable_log.comp hr
  have intlog : Integrable (fun y => Real.log (r y)) M := by
    rw [← proj, integrable_map_measure hlog.aestronglyMeasurable measurable_snd.aemeasurable]
    exact (hU.sub hEIG).congr delta
  have fin := klDiv_ne_top ac (intlog.congr ll.symm)
  have gap : margBound nuT nuY p lik qm - eig nuT nuY p lik = (klDiv M Q).toReal := by
    rw [toReal_klDiv_of_measure_eq ac (by simp), integral_congr_ae ll]
    conv_rhs => rw [← proj, integral_map measurable_snd.aemeasurable hlog.aestronglyMeasurable]
    exact (integral_sub hU hEIG).symm.trans (integral_congr_ae delta)
  refine ⟨fin, gap, by linarith [ENNReal.toReal_nonneg (a := klDiv M Q)], ?_⟩
  rw [← sub_eq_zero, gap, ENNReal.toReal_eq_zero_iff, or_iff_left fin, klDiv_eq_zero_iff]
  change nuY.withDensity _ = nuY.withDensity _ ↔ _
  rw [withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal.aemeasurable hqm.1.1.ennreal_ofReal.aemeasurable]
  constructor
  · intro h
    filter_upwards [h] with y hy
    simpa [ENNReal.toReal_ofReal (m0 y), ENNReal.toReal_ofReal (hqm.1.2.1 y)] using congrArg ENNReal.toReal hy.symm
  · intro h
    filter_upwards [h] with y hy using congrArg ENNReal.ofReal hy.symm

end VariationalBOED
