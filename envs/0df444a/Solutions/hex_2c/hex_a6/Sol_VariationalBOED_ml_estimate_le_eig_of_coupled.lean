-- Prove2me | solution 1 for VariationalBOED.ml_estimate_le_eig_of_coupled
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:29:46.108127+00:00
-- url     : https://prove2.me/submissions/7beee8b2-149f-4555-940a-93a5dd196b63

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (ql : Th → Y → ℝ) (hql : IsValidLikelihoodApprox nuY lik ql)
    (hEIG : Integrable (eigIntegrand nuT p lik) (jointLaw nuT nuY p lik))
    (hI : Integrable (mlIntegrand (marginal nuT p ql) ql) (jointLaw nuT nuY p lik)) :
    mlEstimate nuT nuY p lik (marginal nuT p ql) ql ≤ eig nuT nuY p lik := by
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
  let k (z : Th × Y) := p z.1 * ql z.1 z.2
  let n := marginal nuT p ql
  have hk : Measurable k := (hM.1.1.comp measurable_fst).mul hql.1.1
  have k0 (z) : 0 ≤ k z := mul_nonneg (hM.1.2.1 _) (hql.1.2.1 _ _)
  have ki : Integrable k (nuT.prod nuY) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun θ => (Integrable.of_integral_ne_zero (by rw [hql.1.2.2 θ]; norm_num)).const_mul (p θ)
    · simp only [Real.norm_eq_abs, abs_of_nonneg (k0 _)]
      simp only [k, integral_const_mul, hql.1.2.2, mul_one]
      exact Integrable.of_integral_ne_zero (by rw [hM.1.2.2]; norm_num)
  let F := eigIntegrand nuT p lik - mlIntegrand n ql
  have fi : Integrable F J := hEIG.sub hI
  let G (z : Th × Y) := F z * j z
  have gi : Integrable G (nuT.prod nuY) := by
    have H := (integrable_withDensity_iff hj.ennreal_ofReal (ae_of_all _ fun z => ENNReal.ofReal_lt_top)).1 fi
    simpa [G, ENNReal.toReal_ofReal (j0 _)] using H
  have sameSupport (y) : Function.support (fun θ => j (θ,y)) = Function.support (fun θ => k (θ,y)) := by
    ext θ
    simp only [Function.mem_support, j, k, mul_ne_zero_iff]
    have H := hql.2 θ y
    have := hM.2.2.1 θ y
    have := hql.1.2.1 θ y
    constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by grind⟩
  have fiber : 0 ≤ᵐ[nuY] fun y => ∫ θ, G (θ,y) ∂nuT := by
    filter_upwards [ji.prod_left_ae, ki.prod_left_ae, gi.prod_left_ae] with y hy ky gy
    by_cases hypos : 0 < m y
    · have hn : 0 < n y := by
        apply (integral_pos_iff_support_of_nonneg (fun θ => k0 (θ,y)) ky).2
        rw [← sameSupport]
        exact (integral_pos_iff_support_of_nonneg (fun θ => j0 (θ,y)) hy).1 hypos
      have leint : (∫ θ, j (θ,y) - (m y / n y) * k (θ,y) ∂nuT) ≤ ∫ θ, G (θ,y) ∂nuT := by
        apply integral_mono (hy.sub (ky.const_mul _)) gy
        intro θ
        by_cases hjpos : 0 < j (θ,y)
        · have hl : 0 < lik θ y := by
            by_contra! hh
            have : lik θ y = 0 := le_antisymm hh (hM.2.2.1 _ _)
            simpa [j, this] using hjpos
          have hq := (hql.2 θ y).2 hl
          let t := (ql θ y / n y) / (lik θ y / m y)
          have ht : 0 < t := div_pos (div_pos hq hn) (div_pos hl hypos)
          have he : F (θ,y) = -Real.log t := by
            change Real.log (lik θ y / m y) - Real.log (ql θ y / n y) = -Real.log _
            rw [show Real.log t = _ from Real.log_div (div_pos hq hn).ne' (div_pos hl hypos).ne']
            ring
          have htj : t * j (θ,y) = (m y / n y) * k (θ,y) := by
            dsimp [t,j,k]
            field_simp
          change j (θ,y) - (m y / n y) * k (θ,y) ≤ F (θ,y) * j (θ,y)
          rw [he, ← htj]
          nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos ht) hjpos.le]
        · have hz := le_antisymm (le_of_not_gt hjpos) (j0 (θ,y))
          change j (θ,y) - (m y / n y) * k (θ,y) ≤ F (θ,y) * j (θ,y)
          simp only [hz, mul_zero, zero_sub, neg_nonpos]
          exact mul_nonneg (div_nonneg hypos.le hn.le) (k0 _)
      rw [integral_sub hy (ky.const_mul _), integral_const_mul] at leint
      change m y - m y / n y * n y ≤ _ at leint
      simpa [hn.ne'] using leint
    · have hzero : (fun θ => j (θ,y)) =ᵐ[nuT] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun θ => j0 (θ,y)) hy).1 (le_antisymm (le_of_not_gt hypos) (m0 y))
      have hgz : (fun θ => G (θ,y)) =ᵐ[nuT] 0 := by
        filter_upwards [hzero] with θ h using by simp [G, h]
      simp [integral_congr_ae hgz]
  have nonneg : 0 ≤ ∫ z, F z ∂J := by
    change 0 ≤ ∫ z, F z ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))
    rw [integral_withDensity_eq_integral_toReal_smul hj.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (j0 _), smul_eq_mul]
    simpa only [G, mul_comm] using (integral_prod_symm G gi ▸ integral_nonneg_of_ae fiber : 0 ≤ ∫ z, G z ∂nuT.prod nuY)
  exact sub_nonneg.mp ((integral_sub hEIG hI) ▸ nonneg)

end VariationalBOED
