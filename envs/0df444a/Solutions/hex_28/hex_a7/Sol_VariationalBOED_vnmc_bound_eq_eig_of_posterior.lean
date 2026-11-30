-- Prove2me | solution 1 for VariationalBOED.vnmc_bound_eq_eig_of_posterior
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:22:39.819934+00:00
-- url     : https://prove2.me/submissions/cacb4f0c-63a8-4524-8f29-1b6adbcd3232

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (qv : Y → Th → ℝ) (hq : IsValidVNMCProposal nuT p lik qv)
    (hpost : ∀ y, 0 < marginal nuT p lik y → ∀ θ, qv y θ = posterior nuT p lik y θ) :
    ∀ L : ℕ, 1 ≤ L → vnmcBound nuT nuY p lik qv L = eig nuT nuY p lik := by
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
  intro L hL
  let D (x : (Th × Y) × (Fin L → Th)) := ∏ i, qv x.1.2 (x.2 i)
  have hD : Measurable D := by
    apply Finset.measurable_prod
    intro i _
    exact hq.1.1.1.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have D0 x : 0 ≤ D x := Finset.prod_nonneg fun i _ => hq.1.1.2.1 _ _
  have Done (z : Th × Y) : (∫ v, D (z,v) ∂Measure.pi (fun _ : Fin L => nuT)) = 1 := by
    change (∫ v : Fin L → Th, ∏ i, qv z.2 (v i) ∂Measure.pi (fun _ : Fin L => nuT)) = 1
    rw [integral_fintype_prod_eq_pow (qv z.2), hq.1.1.2.2, one_pow]
  let V := vnmcLaw nuT nuY p lik qv L
  have hfull : Measurable (fun x : (Th × Y) × (Fin L → Th) => j x.1 * D x) :=
    (hj.comp measurable_fst).mul hD
  have hp : V.map Prod.fst = J := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg measurable_fst]
    change (∫⁻ x, g x.1 ∂((nuT.prod nuY).prod (Measure.pi fun _ : Fin L => nuT)).withDensity
      (fun x => ENNReal.ofReal (j x.1 * D x))) = ∫⁻ z, g z ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))
    have hg1 : Measurable (fun x : (Th × Y) × (Fin L → Th) => g x.1) := hg.comp measurable_fst
    rw [lintegral_withDensity_eq_lintegral_mul _ hfull.ennreal_ofReal hg1,
      lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg,
      lintegral_prod _ ((hfull.ennreal_ofReal.mul hg1).aemeasurable)]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (j0 z)]
    have hd : Measurable (fun v => ENNReal.ofReal (D (z,v))) :=
      hD.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    have hweighted : Measurable (fun v => ENNReal.ofReal (j z) * ENNReal.ofReal (D (z,v))) := measurable_const.mul hd
    rw [lintegral_mul_const _ hweighted, lintegral_const_mul _ hd,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero ((Done z).trans_ne one_ne_zero))
        (ae_of_all _ fun v => D0 (z,v)), Done]
    simp
  have supp : ∀ᵐ x ∂V, D x ≠ 0 := by
    apply (ae_withDensity_iff hfull.ennreal_ofReal).2
    exact ae_of_all _ fun x hx he => hx (by simp [he])
  have same : vnmcIntegrand p lik qv L =ᵐ[V] fun x => eigIntegrand nuT p lik x.1 := by
    filter_upwards [supp, ae_of_ae_map measurable_fst.aemeasurable (hp.symm ▸ both)] with x hx h
    have hw (i : Fin L) : p (x.2 i) * lik (x.2 i) x.1.2 / qv x.1.2 (x.2 i) = m x.1.2 := by
      have hn : qv x.1.2 (x.2 i) ≠ 0 := fun e => hx (Finset.prod_eq_zero (Finset.mem_univ i) e)
      have e := hpost x.1.2 h.2 (x.2 i)
      change qv x.1.2 (x.2 i) = _ / m x.1.2 at e
      exact (div_eq_iff hn).2 (by linarith [(eq_div_iff h.2.ne').1 e])
    change Real.log _ - Real.log ((1 / (L : ℝ)) * ∑ i, _) = Real.log (_ / m x.1.2)
    simp_rw [hw]
    have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    simp [nsmul_eq_mul, hn, Real.log_div h.1.ne' h.2.ne']
  unfold vnmcBound eig
  rw [integral_congr_ae same]
  have hmE : Measurable (eigIntegrand nuT p lik) := Real.measurable_log.comp
    (hM.2.1.div (hm.comp measurable_snd))
  exact (integral_map measurable_fst.aemeasurable hmE.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ z, eigIntegrand nuT p lik z ∂μ) hp)

end VariationalBOED
