-- Prove2me | solution 1 for MultiViewRedundancy.gaussian_landmark_variance
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:27:32.627241+00:00
-- url     : https://prove2.me/submissions/6884c836-0a57-4340-8fdd-c6e2dacc79eb

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution (v : ℝ≥0) (hv : 0 < v)
    (ρ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ρ] (hρ : lawXZ ρ = gaussianModel v)
    (hY : ∀ᵐ t ∂ρ, |t.2.2| ≤ 1) :
    landmarkVar ρ ≤ ENNReal.ofReal (1 + (v : ℝ) ^ 2 / (1 + 2 * v)) := by
  haveI : IsProbabilityMeasure (lawXZ ρ) := Measure.isProbabilityMeasure_map (by fun_prop)
  let P := (lawXZ ρ).fst.prod (lawXZ ρ).snd
  let T : ℝ × ℝ → ℝ := fun p => regZ ρ p.2 * densityRatio (lawXZ ρ) p.1 p.2
  suffices h : MemLp T 2 P ∧ (∫ p, T p ^ 2 ∂P) ≤ 1 + (v : ℝ)^2 / (1+2*v) by
    change evariance T P ≤ _
    rw [← ofReal_variance h.1]
    exact ENNReal.ofReal_le_ofReal ((variance_le_expectation_sq h.1.1).trans h.2)
  have hratio : (1 + (v:ℝ))^2 / (1+2*v) = 1 + (v:ℝ)^2/(1+2*v) := by
    field_simp [show (1+2*(v:ℝ)) ≠ 0 by positivity]
    <;> ring
  rw [← hratio]
  let L := ρ.map (fun t => (t.2.1,t.2.2))
  have hfst : L.fst = (lawXZ ρ).snd := by
    unfold L lawXZ Measure.fst Measure.snd
    rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hbound : ∀ᵐ p : ℝ × ℝ ∂L, |p.2| ≤ 1 :=
    (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2 hY
  have hcond : ∀ᵐ z ∂L.fst, ∀ᵐ y ∂L.condKernel z, |y| ≤ 1 := by
    apply Measure.ae_ae_of_ae_compProd (p := fun p : ℝ × ℝ => |p.2| ≤ 1)
    simpa only [Measure.disintegrate] using hbound
  have hreg : ∀ᵐ z ∂(lawXZ ρ).snd, |regZ ρ z| ≤ 1 := by
    rw [← hfst]
    filter_upwards [hcond] with z hz
    simpa [regZ,L,Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (f := id) (C := (1:ℝ)) (show ∀ᵐ y ∂L.condKernel z, ‖id y‖ ≤ 1 by simpa only [id_eq,Real.norm_eq_abs] using hz))
  let g := fun p : ℝ × ℝ => densityRatio (lawXZ ρ) p.1 p.2
  suffices h : MemLp g 2 P ∧ (∫ p, g p ^ 2 ∂P) ≤ (1+(v:ℝ))^2/(1+2*v) by
    have hle : ∀ᵐ p ∂P, ‖T p‖ ≤ ‖g p‖ := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hreg] with p hp
      simpa [T,g,Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hp (abs_nonneg (g p))
    have hzm : Measurable (regZ ρ) := stronglyMeasurable_id.integral_kernel.measurable
    have htm : Measurable T := by dsimp [T,densityRatio]; fun_prop
    have ht := h.1.mono htm.aestronglyMeasurable hle
    refine ⟨ht,(integral_mono_ae ht.integrable_sq h.1.integrable_sq ?_).trans h.2⟩
    filter_upwards [hle] with p hp
    exact sq_le_sq.mpr hp
  dsimp [g,P]
  rw [hρ]
  let H := gaussianReal 0 v
  let N := gaussianReal 0 1
  let S := gaussianReal 0 (v+1)
  have hmarg (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hm : (N.prod N).map f = N) :
      ((H.prod (N.prod N)).map (fun t => t.1 + f t.2)) = S := by
    have hmap := Measure.map_prod_map H (N.prod N) measurable_id hf
    rw [Measure.map_id, hm] at hmap
    have hc : (H.prod N).map (fun p => p.1 + p.2) = S := by
      simpa only [zero_add, Measure.conv, H, N, S] using
        (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := 1))
    rw [hmap, Measure.map_map (by fun_prop) (measurable_id.prodMap hf)] at hc
    exact hc
  have hfirst : (gaussianModel v).fst = S := by
    unfold Measure.fst gaussianModel
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact hmarg Prod.fst measurable_fst (by simp [N])
  have hsecond : (gaussianModel v).snd = S := by
    unfold Measure.snd gaussianModel
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact hmarg Prod.snd measurable_snd (by simp [N])
  unfold densityRatio
  rw [hfirst, hsecond]
  have hmix (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      gaussianModel v A = ∫⁻ h, ((gaussianReal h 1).prod (gaussianReal h 1)) A ∂H := by
    unfold gaussianModel
    rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply ((by fun_prop : Measurable
      (fun t : ℝ × ℝ × ℝ => (t.1+t.2.1,t.1+t.2.2))) hA)]
    apply lintegral_congr
    intro h
    have ht : N.map (h + ·) = gaussianReal h 1 := by
      simpa [N] using (gaussianReal_map_const_add (μ := 0) (v := 1) h)
    rw [← ht, Measure.map_prod_map N N (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) hA]
    rfl
  let J := fun (h : ℝ) (p : ℝ × ℝ) => gaussianPDF h 1 p.1 * gaussianPDF h 1 p.2
  let B : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hjoint : gaussianModel v = B.withDensity (fun p => ∫⁻ h, J h p ∂H) := by
    ext A hA
    rw [hmix A hA, withDensity_apply _ hA]
    have hd (h : ℝ) : (gaussianReal h 1).prod (gaussianReal h 1) = B.withDensity (J h) := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity
        (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    simp_rw [hd, withDensity_apply _ hA]
    apply lintegral_lintegral_swap
    dsimp [J, gaussianPDF, gaussianPDFReal]
    fun_prop
  let s : ℝ≥0 := v+1
  let d : ℝ≥0 := 2*v+1
  let j := fun p : ℝ × ℝ => gaussianPDF 0 s p.1 * gaussianPDF (v*p.1/s) (d/s) p.2
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hvr : (0:ℝ) < v := hv
  have hsr : (0:ℝ) < s := hs
  have hdr : (0:ℝ) < d := hd
  have factor (x z h : ℝ) :
      gaussianPDF 0 v h * (gaussianPDF h 1 x * gaussianPDF h 1 z) =
      j (x,z) * gaussianPDF ((v:ℝ)*(x+z)/d) (v/d) h := by
    dsimp only [j, gaussianPDF]
    simp only [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
    apply congrArg ENNReal.ofReal
    simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_div, sub_zero, mul_one]
    rw [show ∀ a b c e f g : ℝ, (a*b)*(c*e*(f*g)) = (a*(c*f))*(b*(e*g)) by intros; ring,
        show ∀ a b c e f g : ℝ, (a*b*(c*e))*(f*g) = ((a*c)*f)*((b*e)*g) by intros; ring]
    simp only [← Real.exp_add, ← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*(v:ℝ)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*(s:ℝ))]
    congr 1
    · rw [← Real.sqrt_mul (by positivity)]
      congr 2
      field_simp <;> ring
    · congr 1
      dsimp [s,d]
      push_cast
      field_simp
      <;> ring
  have hclosed (p : ℝ × ℝ) : (∫⁻ h, J h p ∂H) = j p := by
    rw [show H = volume.withDensity (gaussianPDF 0 v) from gaussianReal_of_var_ne_zero _ hv.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by dsimp [J,gaussianPDF,gaussianPDFReal]; fun_prop)]
    change (∫⁻ h, gaussianPDF 0 v h * J h p) = j p
    simp_rw [show ∀ h, gaussianPDF 0 v h * J h p =
      j p * gaussianPDF ((v:ℝ)*(p.1+p.2)/d) (v/d) h from fun h => factor p.1 p.2 h]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ (div_ne_zero hv.ne' hd.ne'), mul_one]
  let m := fun p : ℝ × ℝ => gaussianPDF 0 s p.1 * gaussianPDF 0 s p.2
  let R := fun p => j p / m p
  have hm : Measurable m := by dsimp [m,gaussianPDF,gaussianPDFReal]; fun_prop
  have hj : Measurable j := by dsimp [j,gaussianPDF,gaussianPDFReal]; fun_prop
  have hr : Measurable R := hj.div hm
  have hm0 (p) : m p ≠ 0 := mul_ne_zero (gaussianPDF_pos _ hs.ne' _).ne' (gaussianPDF_pos _ hs.ne' _).ne'
  have hmT (p) : m p ≠ ⊤ := ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top
  have hjT (p) : j p ≠ ⊤ := ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top
  have hbase : S.prod S = B.withDensity m := by
    dsimp only [S]
    rw [gaussianReal_of_var_ne_zero _ hs.ne', prod_withDensity (measurable_gaussianPDF _ _)
      (measurable_gaussianPDF _ _)]
  have hmodel : gaussianModel v = (S.prod S).withDensity R := by
    rw [hbase, ← withDensity_mul B hm hr, hjoint]
    apply withDensity_congr_ae
    filter_upwards with p
    rw [hclosed]
    exact (ENNReal.mul_div_cancel (hm0 p) (hmT p)).symm
  have hrn := Measure.rnDeriv_withDensity (S.prod S) hr
  rw [← hmodel] at hrn
  let W : ℝ≥0 := s^2+v^2
  let a := s*W/d
  let b := s*d/W
  let k := fun p : ℝ × ℝ => gaussianPDF 0 a p.1 * gaussianPDF
    (2*(s:ℝ)*v*p.1/W) b p.2
  have hW : 0 < W := by dsimp [W]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : Measurable k := by dsimp [k,gaussianPDF,gaussianPDFReal]; fun_prop
  have hki : ∫⁻ p, k p ∂B = 1 := by
    rw [lintegral_prod _ hk.aemeasurable]
    simp only [k, lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ hb.ne', mul_one, lintegral_gaussianPDF_eq_one _ ha.ne']
  let c : ℝ := (s:ℝ)^2/d
  have hc : 0 < c := by dsimp [c]; positivity
  have pairPDF (u w : ℝ≥0) (l n x z : ℝ) :
      gaussianPDFReal l u x * gaussianPDFReal n w z =
      (2*Real.pi*Real.sqrt ((u:ℝ)*w))⁻¹ *
        Real.exp (-(x-l)^2/(2*u) + -(z-n)^2/(2*w)) := by
    simp only [gaussianPDFReal, Real.exp_add, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_mul (show 0 ≤ (u:ℝ) by positivity), mul_inv_rev]
    have he := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
    field_simp [ne_of_gt Real.pi_pos] <;> rw [he]
  have htilt (p : ℝ × ℝ) : (j p).toReal ^ 2 = c * (m p).toReal * (k p).toReal := by
    rcases p with ⟨x,z⟩
    simp only [j,m,k,ENNReal.toReal_mul,toReal_gaussianPDF,pairPDF,sub_zero]
    have hsd : (s:ℝ) * ↑(d/s) = d := by push_cast; field_simp
    have hab : (a:ℝ) * b = (s:ℝ)*(s:ℝ) := by dsimp [a,b]; push_cast; field_simp
    rw [hsd,hab, Real.sqrt_mul_self hsr.le]
    rw [mul_pow, ← Real.exp_nat_mul, show ∀ A E F G : ℝ,
      c*(A*E)*(F*G) = (c*A*F)*(E*G) by intros; ring, ← Real.exp_add]
    congr 1
    · dsimp [c]
      rw [inv_pow, mul_pow, Real.sq_sqrt hdr.le]
      field_simp
      <;> ring
    · congr 1
      dsimp [a,b,W,s,d]
      push_cast
      field_simp
      <;> ring
  let F := fun p : ℝ × ℝ => (R p).toReal^2
  have hF : Measurable F := hr.ennreal_toReal.pow_const 2
  have hmoment : (∫⁻ p, ENNReal.ofReal (F p) ∂S.prod S) = ENNReal.ofReal c := by
    rw [hbase, lintegral_withDensity_eq_lintegral_mul _ hm hF.ennreal_ofReal]
    calc
      _ = ∫⁻ p, ENNReal.ofReal c * k p ∂B := by
        apply lintegral_congr
        intro p
        have hkT : k p ≠ ⊤ := ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top
        apply (ENNReal.toReal_eq_toReal_iff'
          (ENNReal.mul_ne_top (hmT p) ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkT)).mp
        change (m p * ENNReal.ofReal ((R p).toReal ^ 2)).toReal = _
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        simp only [ENNReal.toReal_mul, F,R, ENNReal.toReal_ofReal (sq_nonneg _),
          ENNReal.toReal_ofReal hc.le, ENNReal.toReal_div,div_pow]
        have hmpos := ENNReal.toReal_pos (hm0 p) (hmT p)
        rw [htilt]
        field_simp
      _ = _ := by rw [lintegral_const_mul _ hk, hki, mul_one]
  have hI : ∫ p, F p ∂S.prod S = c := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun p => sq_nonneg _))
      hF.aestronglyMeasurable, hmoment, ENNReal.toReal_ofReal hc.le]
  have hi : Integrable F (S.prod S) := Integrable.of_integral_ne_zero (hI.trans_ne hc.ne')
  have he := hrn.fun_comp ENNReal.toReal
  have hg2 := (memLp_two_iff_integrable_sq hr.ennreal_toReal.aestronglyMeasurable).2 hi
  refine ⟨hg2.ae_eq he.symm, ?_⟩
  calc
    _ = ∫ p, F p ∂S.prod S := integral_congr_ae (he.pow_const 2)
    _ = c := hI
    _ ≤ _ := by dsimp [c,s,d]; push_cast; apply le_of_eq; ring_nf

end MultiViewRedundancy
