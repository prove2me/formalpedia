-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_6_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:08:55.405819+00:00
-- url     : https://prove2.me/submissions/295654a1-b8bb-4f68-aa6d-236970a464e8

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_ea.hex_c5.Def_RamanujanLostNotebook_PartI_ch15_ch15G
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_d6.hex_d6.Def_RNotes_PartI_Chapter02_Entry_2_2_1
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_6_2_c`

Title: Corrected evaluation of G c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.2, p. 344, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter15
open scoped BigOperators

noncomputable section

/-! Local real-product and eta-norm lemmas reproduced from the pinned
Entry_15_8_1 proof, and fifth-power invariant lemmas adapted from the
pinned Entry_15_6_1 proof. -/

private theorem complexEuler {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  have hm := (RNotes.PartI.Chapter02.qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    _ = ∏' n : ℕ, Complex.ofRealHom (1 - x*x^n) := by
      unfold qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
    _ = _ := hm.symm

private theorem f_eq_real {x : ℝ} (hx : |x| < 1) :
    f x = RNotes.PartI.Chapter02.qPochR x x := by
  unfold f
  rw [complexEuler hx, Complex.ofReal_re]

private theorem complex_f_eq {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (f x : ℂ) := by
  rw [complexEuler hx, f_eq_real hx]

theorem f_pos {x : ℝ} (hx : |x| < 1) : 0 < f x := by
  rw [f_eq_real hx]
  exact RNotes.PartI.Chapter02.qPochR_pos x x hx hx

private def nome (y : ℝ) : ℝ := Real.exp (-2*Real.pi*y)

private theorem nome_pos (y : ℝ) : 0 < nome y := Real.exp_pos _

private theorem nome_lt_one {y : ℝ} (hy : 0 < y) : nome y < 1 := by
  unfold nome
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos Real.pi_pos hy])

private theorem nome_mul (d : ℕ) (y : ℝ) :
    nome ((d : ℝ)*y) = nome y ^ d := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast <;> ring

private def etaNorm (y : ℝ) : ℝ := ‖ModularForm.eta ((y : ℂ)*Complex.I)‖

private theorem etaNorm_formula {y : ℝ} (hy : 0 < y) :
    etaNorm y = Real.exp (-Real.pi*y/12)*f (nome y) := by
  have ha : |nome y| < 1 := by
    rw [abs_of_pos (nome_pos y)]
    exact nome_lt_one hy
  have he : (Real.pi : ℂ)*Complex.I*((y : ℂ)*Complex.I)/12 =
      ((-Real.pi*y/12 : ℝ) : ℂ) := by
    calc
      _ = (Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq : RNotes.PartIII.Chapter06.EtaProductPhase.q ((y : ℂ)*Complex.I) = (nome y : ℂ) := by
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.q nome
    have harg : 2*(Real.pi : ℂ)*Complex.I*((y : ℂ)*Complex.I) =
        ((-2*Real.pi*y : ℝ) : ℂ) := by
      calc
        _ = 2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
    rw [harg, ← Complex.ofReal_exp]
  have hprod : RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct (nome y : ℂ) = (f (nome y) : ℂ) := by
    rw [← complex_f_eq ha]
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct qPochhammerInfinity
    apply tprod_congr
    intro n
    simp [qPochhammerFactor, pow_succ, mul_comm]
  unfold etaNorm
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct, RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct, he, hq, hprod,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (f_pos ha))]

private theorem etaNorm_pos {y : ℝ} (hy : 0 < y) : 0 < etaNorm y := by
  rw [etaNorm_formula hy]
  exact mul_pos (Real.exp_pos _)
    (f_pos (by rw [abs_of_pos (nome_pos y)]; exact nome_lt_one hy))

private theorem etaNorm_inverse_sq {y : ℝ} (hy : 0 < y) :
    etaNorm (1/y)^2 = y*etaNorm y^2 := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz : (y : ℂ)*Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((y : ℂ)*Complex.I).im
    simpa [Complex.mul_im] using hy
  have hm : -1/((y : ℂ)*Complex.I) = ((1/y : ℝ) : ℂ)*Complex.I := by
    apply (div_eq_iff (mul_ne_zero hyc Complex.I_ne_zero)).2
    push_cast
    calc
      (-1 : ℂ) = (1/(y : ℂ))*(y : ℂ)*(Complex.I*Complex.I) := by
        rw [Complex.I_mul_I]
        field_simp [hyc]
      _ = _ := by ring
  have h := RNotes.PartIII.Chapter06.EtaSTTransform.eta_S hz
  change ModularForm.eta (-1/((y : ℂ)*Complex.I)) =
    RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)*ModularForm.eta ((y : ℂ)*Complex.I) at h
  rw [hm] at h
  have hs : ‖RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)‖^2 = y := by
    rw [← norm_pow, RNotes.PartIII.Chapter06.EtaSPhase.sFactor_sq]
    have he : -Complex.I*((y : ℂ)*Complex.I) = (y : ℂ) := by
      calc
        _ = -(y : ℂ)*(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hh := congrArg (fun z : ℂ => ‖z‖^2) h
  change etaNorm (1/y)^2 =
    ‖RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)*ModularForm.eta ((y : ℂ)*Complex.I)‖^2 at hh
  rw [norm_mul, mul_pow, hs] at hh
  exact hh

private theorem abs_disk (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    |t| < 1 := by rwa [abs_of_nonneg h0]

private theorem complex_disk (t : ℝ) (h : |t| < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

private theorem fifth_domain (t : ℝ) (h : domain t) : domain (t^5) :=
  ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 (by decide)⟩

private abbrev UR := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR

private theorem f_pos_dom (t : ℝ) (h : domain t) : 0 < f t :=
  f_pos (abs_disk t h.1.le h.2)

private theorem u_eq_unit (t : ℝ) (h : domain t) :
    u t = Real.rpow t (1/5)*UR t := by
  have hc := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t
    (abs_disk t h.1.le h.2)
  unfold RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC at hc
  change (UR t:ℂ) =
    qPochhammerInfinity (t:ℂ) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^4) ((t:ℂ)^5) /
    (qPochhammerInfinity ((t:ℂ)^2) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^3) ((t:ℂ)^5)) at hc
  simp only [u,Complex.ofReal_pow]
  rw [← hc,Complex.ofReal_re]

private theorem u_eq_old (t : ℝ) (h : domain t) :
    u t = RNotes.PartI.Chapter02.R t := by
  rw [u_eq_unit t h]
  change t^((1:ℝ)/5)*RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR t =
    RNotes.PartI.Chapter02.R t
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit t h.1 h.2).symm

private theorem u_pos (t : ℝ) (h : domain t) : 0 < u t := by
  rw [u_eq_unit t h]
  exact mul_pos (Real.rpow_pos_of_pos h.1 _)
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_pos t
      (abs_disk t h.1.le h.2))

private def S (t : ℝ) : ℝ := (u t)^5 + ((u t)^5)⁻¹

private theorem S_pos (t : ℝ) (h : domain t) : 0 < S t := by
  unfold S
  exact add_pos (pow_pos (u_pos t h) _) (inv_pos.mpr (pow_pos (u_pos t h) _))

private def w (t : ℝ) : ℝ := t * f (t^5)^6 / f t^6

private theorem w_pos (t : ℝ) (h : domain t) : 0 < w t := by
  unfold w
  exact div_pos (mul_pos h.1 (pow_pos (f_pos_dom _ (fifth_domain t h)) _))
    (pow_pos (f_pos_dom t h) _)

private theorem w_inv (t : ℝ) (h : domain t) :
    (w t)⁻¹ = f t^6/(t*f (t^5)^6) := by
  unfold w
  field_simp [h.1.ne',(f_pos_dom t h).ne',
    (f_pos_dom _ (fifth_domain t h)).ne'] <;> ring

private theorem quintic_diff (t : ℝ) (h : domain t) :
    ((u t)^5)⁻¹-(u t)^5=11+(w t)⁻¹ := by
  have hh := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t h.1 h.2
  rw [← u_eq_old t h] at hh
  have h5 := fifth_domain t h
  have hf : RNotes.PartI.Chapter02.T1RRAnalytic.E t=f t :=
    (f_eq_real (abs_disk t h.1.le h.2)).symm
  have hf5 : RNotes.PartI.Chapter02.T1RRAnalytic.E (t^5)=f (t^5) :=
    (f_eq_real (abs_disk _ h5.1.le h5.2)).symm
  rw [hf,hf5,← w_inv t h,one_div] at hh
  linarith only [hh]

private theorem S_sq (t : ℝ) (h : domain t) :
    S t^2=(11+(w t)⁻¹)^2+4 := by
  have hx := pow_ne_zero 5 (u_pos t h).ne'
  have hm : (u t)^5 * ((u t)^5)⁻¹ = 1 := mul_inv_cancel₀ hx
  calc
    _ = (((u t)^5)⁻¹-(u t)^5)^2+4 := by
      unfold S
      linear_combination 4*hm
    _ = _ := by rw [quintic_diff t h]

private def rad (t : ℝ) : ℝ := 125*w t+22+(w t)⁻¹


/-! ## Fifth-power invariant and the Fricke transformation. -/

private theorem nome_domain (y : ℝ) (hy : 0 < y) :
    domain (nome y) :=
  ⟨nome_pos y, nome_lt_one hy⟩

private theorem G_rad (t : ℝ) (h : domain t) :
    ch15G t = 2*Real.sqrt (rad t) := by
  change 2*Real.sqrt (w t)*(u t^5+1/u t^5) = _
  simp only [one_div]
  change 2*Real.sqrt (w t)*S t = _
  have hs : (Real.sqrt (w t)*S t)^2 = rad t := by
    rw [mul_pow, Real.sq_sqrt (w_pos t h).le, S_sq t h, rad]
    field_simp [(w_pos t h).ne'] <;> ring
  rw [← hs, Real.sqrt_sq
    (mul_nonneg (Real.sqrt_nonneg _) (S_pos t h).le)]
  ring

private theorem etaRatio {y : ℝ} (hy : 0 < y) :
    (etaNorm (5*y)/etaNorm y)^6 = w (nome y) := by
  rw [etaNorm_formula (y := 5*y) (by positivity), etaNorm_formula hy,
    show nome (5*y) = nome y^5 by exact nome_mul 5 y]
  let A := Real.exp (-Real.pi*(5*y)/12)
  let B := Real.exp (-Real.pi*y/12)
  have hB : B ≠ 0 := Real.exp_ne_zero _
  have hf : f (nome y) ≠ 0 := (f_pos_dom _ (nome_domain y hy)).ne'
  have he : A^6 = nome y*B^6 := by
    dsimp only [A,B,nome]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast <;> ring
  change (A*f (nome y^5)/(B*f (nome y)))^6 = _
  unfold w
  rw [div_pow, mul_pow A, mul_pow B, he]
  field_simp [hB,hf] <;> ring

private theorem w_pair :
    w (nome (1/5))*w (nome 1) = 1/125 := by
  have hi := etaNorm_inverse_sq (y := 5) (by norm_num)
  have hp : etaNorm (1/5)^6 = 125*etaNorm 5^6 := by
    calc
      _ = (etaNorm (1/5)^2)^3 := by ring
      _ = (5*etaNorm 5^2)^3 := by rw [hi]
      _ = _ := by ring
  rw [← etaRatio (y := 1/5) (by norm_num),
    ← etaRatio (y := 1) (by norm_num),
    show (5:ℝ)*(1/5)=1 by norm_num, mul_one]
  simp only [div_pow]
  rw [hp]
  have h1 := (etaNorm_pos (y := 1) (by norm_num)).ne'
  have h5 := (etaNorm_pos (y := 5) (by norm_num)).ne'
  field_simp [h1,h5] <;> ring

/-! ## Evaluation at the fixed point i of modular inversion.

The existing RRModInversion_axiom is a theorem with a proof body in
Entry_2_2_1, despite its historical name.
-/

private theorem rrMod_I :
    RNotes.PartI.Chapter02.Entry_2_2_1.rrMod Complex.I =
      (u (nome 1) : ℂ) := by
  have hq := nome_domain 1 (by norm_num)
  have harg : 2*(Real.pi:ℂ)*Complex.I*Complex.I =
      ((-2*Real.pi*1 : ℝ) : ℂ) := by
    calc
      _ = 2*(Real.pi:ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hn : RNotes.PartI.Chapter02.Entry_2_2_1.nome Complex.I =
      (nome 1 : ℂ) := by
    unfold RNotes.PartI.Chapter02.Entry_2_2_1.nome nome
    rw [harg, ← Complex.ofReal_exp]
  have hp : Complex.exp (2*(Real.pi:ℂ)*Complex.I*Complex.I/5) =
      ((Real.rpow (nome 1) (1/5:ℝ)) : ℂ) := by
    change _ = ((nome 1 ^ (1/5:ℝ) : ℝ) : ℂ)
    rw [harg, Real.rpow_def_of_pos (nome_pos 1), nome, Real.log_exp,
      Complex.ofReal_exp]
    congr 1
    push_cast <;> ring
  have hu := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast
    (nome 1) (abs_disk _ hq.1.le hq.2)
  unfold RNotes.PartI.Chapter02.Entry_2_2_1.rrMod
  rw [hn,hp,← hu,u_eq_unit _ hq,Complex.ofReal_mul]

private theorem rr_I_difference :
    (u (nome 1))⁻¹-u (nome 1) = 1+Real.sqrt 5 := by
  have h := RNotes.PartI.Chapter02.Entry_2_2_1.RRModInversion_axiom
    Complex.I (by simp)
  have hI : -1/Complex.I = Complex.I := by
    apply (div_eq_iff Complex.I_ne_zero).2
    simp [Complex.I_mul_I]
  rw [hI,rrMod_I] at h
  let x := u (nome 1)
  have hx : 0 < x := u_pos _ (nome_domain 1 (by norm_num))
  have hr : x*(RNotes.PartI.Chapter02.Entry_2_2_1.gold+x) =
      1-RNotes.PartI.Chapter02.Entry_2_2_1.gold*x := by
    change (x:ℂ)*((RNotes.PartI.Chapter02.Entry_2_2_1.gold:ℂ)+(x:ℂ)) =
      1-(RNotes.PartI.Chapter02.Entry_2_2_1.gold:ℂ)*(x:ℂ) at h
    exact_mod_cast h
  unfold RNotes.PartI.Chapter02.Entry_2_2_1.gold at hr
  change x⁻¹-x = 1+Real.sqrt 5
  apply mul_left_cancel₀ hx.ne'
  calc
    x*(x⁻¹-x) = 1-x^2 := by
      rw [mul_sub, mul_inv_cancel₀ hx.ne']
      ring
    _ = x*(1+Real.sqrt 5) := by nlinarith only [hr]

private theorem fifth_difference (x : ℝ) (hx : x ≠ 0) :
    (x⁻¹-x)^5+5*(x⁻¹-x)^3+5*(x⁻¹-x) =
      (x^5)⁻¹-x^5 := by
  field_simp [hx] <;> ring

private theorem fifth_constant :
    (1+Real.sqrt (5:ℝ))^5+5*(1+Real.sqrt 5)^3+
      5*(1+Real.sqrt 5) = 261+125*Real.sqrt 5 := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination
    ((Real.sqrt (5:ℝ))^3+5*(Real.sqrt (5:ℝ))^2+
      20*Real.sqrt 5+50)*hs

private theorem w_inv_I :
    (w (nome 1))⁻¹ = 125*(2+Real.sqrt 5) := by
  have hq := nome_domain 1 (by norm_num)
  have hf := fifth_difference (u (nome 1)) (u_pos _ hq).ne'
  rw [rr_I_difference, fifth_constant] at hf
  have h := quintic_diff (nome 1) hq
  linarith only [hf,h]

private theorem w_at_target :
    w (nome (1/5)) = 2+Real.sqrt 5 := by
  have hw := (w_pos _ (nome_domain 1 (by norm_num))).ne'
  have hprod : w (nome 1)*(125*(2+Real.sqrt 5)) = 1 := by
    rw [← w_inv_I, mul_inv_cancel₀ hw]
  apply mul_right_cancel₀ hw
  calc
    w (nome (1/5))*w (nome 1) = 1/125 := w_pair
    _ = (2+Real.sqrt 5)*w (nome 1) := by linarith only [hprod]

/-! ## Positive square-root normalization at the desired nome. -/

private theorem inv_two_sqrt_five :
    (2+Real.sqrt (5:ℝ))⁻¹ = Real.sqrt 5-2 := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : (2+Real.sqrt (5:ℝ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn]
  nlinarith only [hs]

private theorem quarter_sq :
    (Real.rpow 5 (1/4:ℝ))^2 = Real.sqrt 5 := by
  change ((5:ℝ)^(1/4:ℝ))^2 = Real.sqrt 5
  calc
    _ = (5:ℝ)^((1/4:ℝ)*2) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5),Real.rpow_two]
    _ = _ := by rw [Real.sqrt_eq_rpow]; norm_num

private theorem rad_at_target :
    rad (nome (1/5)) =
      (3*Real.rpow 5 (1/4:ℝ)*(3+Real.sqrt 5))^2 := by
  unfold rad
  rw [w_at_target,inv_two_sqrt_five,mul_pow,mul_pow,quarter_sq]
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-54-9*Real.sqrt (5:ℝ))*hs

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open scoped BigOperators
theorem solution  :
    ch15G (Real.exp (-2 * Real.pi / 5)) =
      6 * Real.rpow 5 (1 / 4 : ℝ) * (3 + Real.sqrt 5) := by
  have hq : nome (1/5) = Real.exp (-2*Real.pi/5) := by
    unfold nome
    congr 1 <;> ring
  have hquarter : 0 ≤ Real.rpow 5 (1/4:ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 5) _).le
  have hroot : 0 ≤ 3*Real.rpow 5 (1/4:ℝ)*(3+Real.sqrt 5) :=
    mul_nonneg (mul_nonneg (by norm_num) hquarter)
      (add_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [← hq, G_rad _ (nome_domain (1/5) (by norm_num)), rad_at_target,
    Real.sqrt_sq hroot]
  ring