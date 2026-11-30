-- Prove2me | solution 1 for VariationalBOED.eig_ge_posterior_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:31:22.717101+00:00
-- url     : https://prove2.me/submissions/d98a8443-89c3-4657-882a-5304fc678744

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (q : Y → Th → ℝ) (hq : IsValidPosteriorApprox nuT p lik q)
    (hEIG : Integrable (eigIntegrand nuT p lik) (jointLaw nuT nuY p lik))
    (hL : Integrable (postIntegrand p q) (jointLaw nuT nuY p lik)) :
    (∫⁻ y, klDiv (densMeasure nuT (posterior nuT p lik y)) (densMeasure nuT (q y))
        ∂marginalLaw nuT nuY p lik) ≠ ⊤ ∧
    eig nuT nuY p lik - postBound nuT nuY p lik q =
      (∫⁻ y, klDiv (densMeasure nuT (posterior nuT p lik y)) (densMeasure nuT (q y))
        ∂marginalLaw nuT nuY p lik).toReal ∧
    postBound nuT nuY p lik q ≤ eig nuT nuY p lik ∧
    (postBound nuT nuY p lik q = eig nuT nuY p lik ↔
      ∀ᵐ y ∂marginalLaw nuT nuY p lik, q y =ᵐ[nuT] posterior nuT p lik y) := by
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
  let F := eigIntegrand nuT p lik - postIntegrand p q
  let G (z : Th × Y) := F z * j z
  have fi : Integrable F J := hEIG.sub hL
  have gi : Integrable G (nuT.prod nuY) := by
    have H := (integrable_withDensity_iff hj.ennreal_ofReal (ae_of_all _ fun z => ENNReal.ofReal_lt_top)).1 fi
    simpa [G, ENNReal.toReal_ofReal (j0 _)] using H
  let A (y : Y) := (∫ θ, G (θ,y) ∂nuT) / m y
  have Aint : Integrable A M := by
    apply (integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    have hA : AEMeasurable A nuY := gi.integral_prod_right.aemeasurable.div hm.aemeasurable
    apply gi.integral_prod_right.mono ((hA.mul hm.ennreal_ofReal.ennreal_toReal.aemeasurable).aestronglyMeasurable)
    filter_upwards with y
    simp only [A, ENNReal.toReal_ofReal (m0 y)]
    by_cases h : m y = 0 <;> simp [h, abs_of_nonneg (m0 y), ENNReal.toReal_ofReal (m0 y)]
  let K (y : Y) := klDiv (densMeasure nuT (posterior nuT p lik y)) (densMeasure nuT (q y))
  have aeF : ∀ z : Th × Y, m z.2 ≠ 0 → j z ≠ 0 →
      F z = Real.log (posterior nuT p lik z.2 z.1 / q z.2 z.1) := by
    intro z hmz hjz
    have hjp := lt_of_le_of_ne (j0 z) hjz.symm
    have hp : p z.1 ≠ 0 := fun e => hjz (by simp [j,e])
    have hl : lik z.1 z.2 ≠ 0 := fun e => hjz (by simp [j,e])
    have hm' := lt_of_le_of_ne (m0 _) hmz.symm
    have hq' := (hq.2 z.2 hm' z.1).2 (div_pos hjp hm')
    change Real.log (lik z.1 z.2 / m z.2) - Real.log (q z.2 z.1 / p z.1) =
      Real.log ((p z.1 * lik z.1 z.2 / m z.2) / q z.2 z.1)
    rw [Real.log_div hl hmz, Real.log_div hq'.ne' hp, Real.log_div (div_ne_zero (mul_ne_zero hp hl) hmz) hq'.ne',
      Real.log_div (mul_ne_zero hp hl) hmz, Real.log_mul hp hl]
    ring
  have fiber : ∀ᵐ y ∂M, K y = ENNReal.ofReal (A y) ∧ 0 ≤ A y ∧
      (K y = 0 ↔ q y =ᵐ[nuT] posterior nuT p lik y) := by
    apply (ae_withDensity_iff hm.ennreal_ofReal).2
    filter_upwards [ji.prod_left_ae, gi.prod_left_ae] with y hy gy hym
    have ym : 0 < m y := by simpa using (pos_iff_ne_zero.mpr hym)
    let a := posterior nuT p lik y
    let b := q y
    have ha : Measurable a := (hj.comp (measurable_id.prodMk measurable_const)).div_const _
    have hb : Measurable b := hq.1.1.comp (measurable_const.prodMk measurable_id)
    have ha0 θ : 0 ≤ a θ := div_nonneg (j0 (θ,y)) ym.le
    have hb0 θ : 0 ≤ b θ := hq.1.2.1 _ _
    have aone : (∫ θ, a θ ∂nuT) = 1 := by
      change (∫ θ, j (θ,y) / m y ∂nuT) = 1
      rw [integral_div]; exact div_self ym.ne'
    have prob (d : Th → ℝ) (hd : ∀ θ, 0 ≤ d θ) (hone : (∫ θ, d θ ∂nuT) = 1) :
        IsProbabilityMeasure (densMeasure nuT d) := by
      constructor
      have hi := Integrable.of_integral_ne_zero (hone.trans_ne one_ne_zero)
      simp [densMeasure, withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hd), hone]
    let U := densMeasure nuT a
    let V := densMeasure nuT b
    letI : IsProbabilityMeasure U := prob a ha0 aone
    letI : IsProbabilityMeasure V := prob b hb0 (hq.1.2.2 _)
    have hr : Measurable (fun θ => a θ / b θ) := ha.div hb
    have factor : U = V.withDensity (fun θ => ENNReal.ofReal (a θ / b θ)) := by
      unfold U V densMeasure
      rw [← withDensity_mul nuT hb.ennreal_ofReal hr.ennreal_ofReal]
      congr 1
      funext θ
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hb0 _)]
      congr 1
      by_cases h : b θ = 0
      · have hz : a θ = 0 := le_antisymm (le_of_not_gt fun h' => ((hq.2 y ym θ).2 h').ne' h) (ha0 _)
        simp [hz,h]
      · field_simp
    have ac : U ≪ V := factor ▸ withDensity_absolutelyContinuous _ _
    have rn : U.rnDeriv V =ᵐ[V] fun θ => ENNReal.ofReal (a θ / b θ) := by
      rw [factor]; exact Measure.rnDeriv_withDensity _ hr.ennreal_ofReal
    have eq : llr U V =ᵐ[U] fun θ => F (θ,y) := by
      have nz : ∀ᵐ θ ∂U, a θ ≠ 0 := (ae_withDensity_iff ha.ennreal_ofReal).2 (ae_of_all _ fun θ h e => h (by simp [e]))
      filter_upwards [nz, ac.ae_le rn] with θ hn hθ
      have hz : j (θ,y) ≠ 0 := fun e => hn (by change j (θ,y) / m y = 0; simp [e])
      have H : F (θ,y) = Real.log (a θ / b θ) := aeF (θ,y) ym.ne' hz
      simp [llr,hθ, ENNReal.toReal_ofReal (div_nonneg (ha0 _) (hb0 _)), H]
    have w θ : F (θ,y) * a θ = G (θ,y) / m y := by dsimp [a, posterior,G,j,m]; ring
    have ifi : Integrable (fun θ => F (θ,y)) U := by
      apply (integrable_withDensity_iff ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
      simpa only [ENNReal.toReal_ofReal (ha0 _), w] using gy.div_const (m y)
    have value : (K y).toReal = A y := by
      change (klDiv U V).toReal = _
      rw [toReal_klDiv_of_measure_eq ac (by simp), integral_congr_ae eq]
      unfold U densMeasure
      rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (ha0 _), smul_eq_mul, mul_comm (a _) _, w, integral_div, A]
    have fin : K y ≠ ⊤ := klDiv_ne_top ac (ifi.congr eq.symm)
    refine ⟨value ▸ ENNReal.ofReal_toReal fin |>.symm, value ▸ ENNReal.toReal_nonneg, ?_⟩
    change klDiv U V = 0 ↔ _
    rw [klDiv_eq_zero_iff]
    change nuT.withDensity _ = nuT.withDensity _ ↔ _
    rw [withDensity_eq_iff_of_sigmaFinite ha.ennreal_ofReal.aemeasurable hb.ennreal_ofReal.aemeasurable]
    constructor
    · intro h
      filter_upwards [h] with θ hh
      simpa [ENNReal.toReal_ofReal (ha0 θ), ENNReal.toReal_ofReal (hb0 θ)] using congrArg ENNReal.toReal hh.symm
    · intro h
      filter_upwards [h] with θ hh using congrArg ENNReal.ofReal hh.symm
  have ann : 0 ≤ᵐ[M] A := fiber.mono fun _ h => h.2.1
  have klval : (∫⁻ y, K y ∂M) = ENNReal.ofReal (∫ y, A y ∂M) :=
    (lintegral_congr_ae (fiber.mono fun _ h => h.1)).trans (ofReal_integral_eq_lintegral_ofReal Aint ann).symm
  have convA : (∫ y, A y ∂M) = ∫ z, F z ∂J := by
    unfold M J jointLaw densMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hj.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (m0 _), ENNReal.toReal_ofReal (j0 _), smul_eq_mul]
    change _ = ∫ z, j z * F z ∂nuT.prod nuY
    simp_rw [mul_comm (j _) _, ← show ∀ z, G z = F z * j z from fun _ => rfl]
    rw [integral_prod_symm _ gi]
    apply integral_congr_ae
    filter_upwards [ji.prod_left_ae] with y hy
    by_cases h : m y = 0
    · have hz := (integral_eq_zero_iff_of_nonneg (fun θ => j0 (θ,y)) hy).1 h
      have hgz : (fun θ => G (θ,y)) =ᵐ[nuT] 0 := hz.mono fun θ he => by simp [G, he]
      simp [h,integral_congr_ae hgz]
    · dsimp [A]; field_simp
  have gap : eig nuT nuY p lik - postBound nuT nuY p lik q = ∫ y, A y ∂M :=
    (integral_sub hEIG hL).symm.trans convA.symm
  have nn := integral_nonneg_of_ae ann
  refine ⟨klval ▸ ENNReal.ofReal_ne_top, ?_, by linarith, ?_⟩
  · change _ = (∫⁻ y, K y ∂M).toReal
    rw [klval, ENNReal.toReal_ofReal nn,gap]
  · have zero : (∫ y, A y ∂M) = 0 ↔ ∀ᵐ y ∂M, q y =ᵐ[nuT] posterior nuT p lik y := by
      rw [integral_eq_zero_iff_of_nonneg_ae ann Aint]
      constructor
      · intro h
        filter_upwards [fiber,h] with y hy he
        exact hy.2.2.mp (by rw [hy.1]; simp [show A y = 0 from he])
      · intro h
        filter_upwards [fiber,h] with y hy he
        have hn := hy.2.2.mpr he
        rw [hy.1, ENNReal.ofReal_eq_zero] at hn
        exact le_antisymm hn hy.2.1
    change _ ↔ ∀ᵐ y ∂M, q y =ᵐ[nuT] posterior nuT p lik y
    rw [← zero, ← gap]
    constructor <;> intro H <;> linarith

end VariationalBOED
