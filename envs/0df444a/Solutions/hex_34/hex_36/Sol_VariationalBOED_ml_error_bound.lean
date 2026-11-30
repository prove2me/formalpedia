-- Prove2me | solution 1 for VariationalBOED.ml_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:47:07.165432+00:00
-- url     : https://prove2.me/submissions/6e42ffdf-4499-47d3-b892-dc75846ade66

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (qm : Y → ℝ) (hqm : IsValidMarginalApprox nuT nuY p lik qm)
    (ql : Th → Y → ℝ) (hql : IsValidLikelihoodApprox nuY lik ql)
    (hlik : Integrable (fun z : Th × Y => Real.log (lik z.1 z.2)) (jointLaw nuT nuY p lik))
    (hmarg : Integrable (fun z : Th × Y => Real.log (marginal nuT p lik z.2))
      (jointLaw nuT nuY p lik))
    (hqmi : Integrable (fun z : Th × Y => Real.log (qm z.2)) (jointLaw nuT nuY p lik))
    (hqli : Integrable (fun z : Th × Y => Real.log (ql z.1 z.2)) (jointLaw nuT nuY p lik)) :
    |mlEstimate nuT nuY p lik qm ql - eig nuT nuY p lik| ≤
      -(∫ z, (Real.log (qm z.2) + Real.log (ql z.1 z.2)) ∂jointLaw nuT nuY p lik) +
        (-diffEntropy nuY (marginal nuT p lik) -
          ∫ θ, diffEntropy nuY (lik θ) ∂densMeasure nuT p) ∧
    (-(∫ z, (Real.log (qm z.2) + Real.log (ql z.1 z.2)) ∂jointLaw nuT nuY p lik) +
        (-diffEntropy nuY (marginal nuT p lik) -
          ∫ θ, diffEntropy nuY (lik θ) ∂densMeasure nuT p) = 0 ↔
      qm =ᵐ[nuY] marginal nuT p lik ∧
        ∀ᵐ z ∂(densMeasure nuT p).prod nuY, ql z.1 z.2 = lik z.1 z.2) := by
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
  have gm (μ : Measure Y) (a b : Y → ℝ) (ha : Measurable a)
      (ai : Integrable a μ) (bi : Integrable b μ) (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x)
      (hs : ∀ x, 0 < a x ↔ 0 < b x) (mass : (∫ x, a x ∂μ) = ∫ x, b x ∂μ)
      (logi : Integrable (fun x => Real.log (a x / b x)) (densMeasure μ a)) :
      0 ≤ (∫ x, Real.log (a x / b x) ∂densMeasure μ a) ∧
      ((∫ x, Real.log (a x / b x) ∂densMeasure μ a) = 0 ↔ a =ᵐ[μ] b) := by
    let t x := Real.log (a x / b x) * a x
    have ti : Integrable t μ := by
      have H := (integrable_withDensity_iff ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 logi
      simpa only [t, ENNReal.toReal_ofReal (a0 _)] using H
    have integ : (∫ x, Real.log (a x / b x) ∂densMeasure μ a) = ∫ x, t x ∂μ := by
      unfold densMeasure
      rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [t, ENNReal.toReal_ofReal (a0 _), smul_eq_mul, mul_comm]
    let d x := t x - (a x - b x)
    have di : Integrable d μ := ti.sub (ai.sub bi)
    have cert x : 0 ≤ d x ∧ (d x = 0 ↔ a x = b x) := by
      by_cases hx : 0 < a x
      · have hb := (hs x).1 hx
        have id : d x = ((b x / a x - 1) - Real.log (b x / a x)) * a x := by
          simp only [d,t,Real.log_div hx.ne' hb.ne',Real.log_div hb.ne' hx.ne']
          field_simp
          <;> ring
        rw [id]
        have hpos := div_pos hb hx
        constructor
        · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hpos)) hx.le
        · constructor
          · intro h
            by_contra hn
            have H := Real.log_lt_sub_one_of_pos hpos (fun he => hn (by linarith [(div_eq_iff hx.ne').1 he]))
            exact (mul_pos (sub_pos.mpr H) hx).ne' h
          · intro e
            simp [e,hb.ne']
      · have h := le_antisymm (le_of_not_gt hx) (a0 x)
        have hb := le_antisymm (le_of_not_gt fun h => hx ((hs x).2 h)) (b0 x)
        simp [d,t,h,hb]
    have id : (∫ x, d x ∂μ) = ∫ x, t x ∂μ := by
      rw [show (∫ x, d x ∂μ) = _ from integral_sub ti (ai.sub bi), integral_sub ai bi, mass]; ring
    rw [integ, ← id]
    refine ⟨integral_nonneg (fun x => (cert x).1), ?_⟩
    rw [integral_eq_zero_iff_of_nonneg (fun x => (cert x).1) di]
    exact eventually_congr (ae_of_all _ fun x => (cert x).2)
  have gj (μ : Measure (Th × Y)) (a b : (Th × Y) → ℝ) (ha : Measurable a)
      (ai : Integrable a μ) (bi : Integrable b μ) (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x)
      (hs : ∀ x, 0 < a x ↔ 0 < b x) (mass : (∫ x, a x ∂μ) = ∫ x, b x ∂μ)
      (logi : Integrable (fun x => Real.log (a x / b x)) (densMeasure μ a)) :
      0 ≤ (∫ x, Real.log (a x / b x) ∂densMeasure μ a) ∧
      ((∫ x, Real.log (a x / b x) ∂densMeasure μ a) = 0 ↔ a =ᵐ[μ] b) := by
    let t x := Real.log (a x / b x) * a x
    have ti : Integrable t μ := by
      have H := (integrable_withDensity_iff ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 logi
      simpa only [t, ENNReal.toReal_ofReal (a0 _)] using H
    have integ : (∫ x, Real.log (a x / b x) ∂densMeasure μ a) = ∫ x, t x ∂μ := by
      unfold densMeasure
      rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [t, ENNReal.toReal_ofReal (a0 _), smul_eq_mul, mul_comm]
    let d x := t x - (a x - b x)
    have di : Integrable d μ := ti.sub (ai.sub bi)
    have cert x : 0 ≤ d x ∧ (d x = 0 ↔ a x = b x) := by
      by_cases hx : 0 < a x
      · have hb := (hs x).1 hx
        have id : d x = ((b x / a x - 1) - Real.log (b x / a x)) * a x := by
          simp only [d,t,Real.log_div hx.ne' hb.ne',Real.log_div hb.ne' hx.ne']
          field_simp
          <;> ring
        rw [id]
        have hpos := div_pos hb hx
        constructor
        · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hpos)) hx.le
        · constructor
          · intro h
            by_contra hn
            have H := Real.log_lt_sub_one_of_pos hpos (fun he => hn (by linarith [(div_eq_iff hx.ne').1 he]))
            exact (mul_pos (sub_pos.mpr H) hx).ne' h
          · intro e
            simp [e,hb.ne']
      · have h := le_antisymm (le_of_not_gt hx) (a0 x)
        have hb := le_antisymm (le_of_not_gt fun h => hx ((hs x).2 h)) (b0 x)
        simp [d,t,h,hb]
    have id : (∫ x, d x ∂μ) = ∫ x, t x ∂μ := by
      rw [show (∫ x, d x ∂μ) = _ from integral_sub ti (ai.sub bi), integral_sub ai bi, mass]; ring
    rw [integ, ← id]
    refine ⟨integral_nonneg (fun x => (cert x).1), ?_⟩
    rw [integral_eq_zero_iff_of_nonneg (fun x => (cert x).1) di]
    exact eventually_congr (ae_of_all _ fun x => (cert x).2)
  let Dm (y : Y) := Real.log (m y / qm y)
  let Dj (z : Th × Y) := Real.log (j z / k z)
  have dhm : Measurable Dm := Real.measurable_log.comp (hm.div hqm.1.1)
  have rm : (fun z : Th × Y => Dm z.2) =ᵐ[J] fun z => Real.log (m z.2) - Real.log (qm z.2) := by
    filter_upwards [both] with z hz using Real.log_div hz.2.ne' ((hqm.2 _).2 hz.2).ne'
  have dmint : Integrable Dm M := by
    rw [← proj, integrable_map_measure dhm.aestronglyMeasurable measurable_snd.aemeasurable]
    exact (hmarg.sub hqmi).congr rm.symm
  have rj : Dj =ᵐ[J] fun z => Real.log (lik z.1 z.2) - Real.log (ql z.1 z.2) := by
    apply (ae_withDensity_iff hj.ennreal_ofReal).2
    apply ae_of_all
    intro z hz
    have hp : p z.1 ≠ 0 := fun e => hz (by simp [j,e])
    have hl : lik z.1 z.2 ≠ 0 := fun e => hz (by simp [j,e])
    have hq := ((hql.2 _ _).2 (lt_of_le_of_ne (hM.2.2.1 _ _) hl.symm)).ne'
    change Real.log ((p z.1 * lik z.1 z.2) / (p z.1 * ql z.1 z.2)) = _
    rw [mul_div_mul_left _ _ hp, Real.log_div hl hq]
  have djint : Integrable Dj J := (hlik.sub hqli).congr rj.symm
  have s1 := gm nuY m qm hm mi (Integrable.of_integral_ne_zero (hqm.1.2.2.trans_ne one_ne_zero))
    m0 hqm.1.2.1 (fun y => (hqm.2 y).symm) (mone.trans hqm.1.2.2.symm) dmint
  have ks (z) : 0 < j z ↔ 0 < k z := by
    by_cases hp : p z.1 = 0
    · simp [j,k,hp]
    · have hpos := lt_of_le_of_ne (hM.1.2.1 z.1) (Ne.symm hp)
      simpa only [j,k,mul_pos_iff_of_pos_left hpos] using (hql.2 _ _).symm
  have kmass : (∫ z, j z ∂nuT.prod nuY) = ∫ z, k z ∂nuT.prod nuY := by
    rw [integral_prod _ ji, integral_prod _ ki]
    simp [jmass,k,integral_const_mul,hql.1.2.2]
  have s2 := gj _ j k hj ji ki j0 k0 ks kmass djint
  have dmval : (∫ y, Dm y ∂M) = (∫ z, Real.log (m z.2) ∂J) - ∫ z, Real.log (qm z.2) ∂J := by
    rw [← proj, integral_map measurable_snd.aemeasurable dhm.aestronglyMeasurable, ← integral_sub hmarg hqmi]
    exact integral_congr_ae rm
  have djval : (∫ z, Dj z ∂J) = (∫ z, Real.log (lik z.1 z.2) ∂J) - ∫ z, Real.log (ql z.1 z.2) ∂J := by
    rw [integral_congr_ae rj, integral_sub hlik hqli]
  have ment : -diffEntropy nuY m = ∫ z, Real.log (m z.2) ∂J := by
    have hlog : Measurable (fun y => Real.log (m y)) := Real.measurable_log.comp hm
    rw [← integral_map measurable_snd.aemeasurable hlog.aestronglyMeasurable, proj]
    unfold M diffEntropy densMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (m0 _)]
  have lent : -(∫ θ, diffEntropy nuY (lik θ) ∂densMeasure nuT p) = ∫ z, Real.log (lik z.1 z.2) ∂J := by
    have li := (integrable_withDensity_iff hj.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hlik
    have li' : Integrable (fun z => j z * Real.log (lik z.1 z.2)) (nuT.prod nuY) := by
      simpa only [ENNReal.toReal_ofReal (j0 _), mul_comm] using li
    unfold J jointLaw densMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hj.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hM.1.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (j0 _), ENNReal.toReal_ofReal (hM.1.2.1 _), smul_eq_mul]
    rw [integral_prod _ li']
    simp [j, diffEntropy, mul_assoc, integral_const_mul, integral_neg]
  have evalue : eig nuT nuY p lik = (∫ z, Real.log (lik z.1 z.2) ∂J) - ∫ z, Real.log (m z.2) ∂J := by
    rw [← integral_sub hlik hmarg]
    apply integral_congr_ae
    filter_upwards [both] with z hz using Real.log_div hz.1.ne' hz.2.ne'
  have ivalue : mlEstimate nuT nuY p lik qm ql = (∫ z, Real.log (ql z.1 z.2) ∂J) - ∫ z, Real.log (qm z.2) ∂J := by
    rw [← integral_sub hqli hqmi]
    apply integral_congr_ae
    filter_upwards [both] with z hz using Real.log_div ((hql.2 _ _).2 hz.1).ne' ((hqm.2 _).2 hz.2).ne'
  have qeq : j =ᵐ[nuT.prod nuY] k ↔ ∀ᵐ z ∂(densMeasure nuT p).prod nuY, ql z.1 z.2 = lik z.1 z.2 := by
    unfold densMeasure
    have hmP : Measurable (fun z : Th × Y => ENNReal.ofReal (p z.1)) := hM.1.1.ennreal_ofReal.comp measurable_fst
    rw [prod_withDensity_left hM.1.1.ennreal_ofReal, ae_withDensity_iff hmP]
    constructor
    · intro hh
      filter_upwards [hh] with z hz hp
      exact ((mul_right_inj' (show p z.1 ≠ 0 from fun h => hp (by simp [h]))).mp hz).symm
    · intro hh
      filter_upwards [hh] with z hz
      by_cases h : p z.1 = 0
      · simp [j,k,h]
      · have hp := lt_of_le_of_ne (hM.1.2.1 z.1) (Ne.symm h)
        simp [j,k,hz (ENNReal.ofReal_pos.mpr hp).ne']
  change 0 ≤ (∫ y, Dm y ∂M) ∧ ((∫ y, Dm y ∂M) = 0 ↔ m =ᵐ[nuY] qm) at s1
  change 0 ≤ (∫ z, Dj z ∂J) ∧ ((∫ z, Dj z ∂J) = 0 ↔ j =ᵐ[nuT.prod nuY] k) at s2
  change -diffEntropy nuY (marginal nuT p lik) = _ at ment
  rw [integral_add hqmi hqli, ment, sub_eq_add_neg _ (∫ θ, diffEntropy nuY (lik θ) ∂densMeasure nuT p), lent, evalue, ivalue]
  rw [dmval] at s1
  rw [djval] at s2
  constructor
  · rw [abs_le]; constructor <;> linarith [s1.1,s2.1]
  · have comm : qm =ᵐ[nuY] m ↔ m =ᵐ[nuY] qm := ⟨EventuallyEq.symm, EventuallyEq.symm⟩
    change _ ↔ qm =ᵐ[nuY] m ∧ _
    rw [← qeq, ← s2.2, comm, ← s1.2]
    constructor
    · intro h; constructor <;> linarith [s1.1,s2.1]
    · rintro ⟨a,b⟩; linarith

end VariationalBOED
