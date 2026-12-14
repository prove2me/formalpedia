-- Prove2me | Definitions.hex_1e.hex_92.Def_RNotes_P2M_PartI_lemma_1_10_1_p06
-- name    : RNotes_P2M_PartI_lemma_1_10_1_p06
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T04:57:55.380816+00:00
-- url     : https://prove2.me/theorems/1e92544d-8f9f-545d-a4be-b3c872c49bc7
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_1_10_1_p06
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_1_10_1_p06` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_1_10_1_p06 of the rnote repository at d8d674d3.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false
/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_10_1_p06`

Title: Local minus radical identity with negative outer root.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.1, p. 45, eq. (1.10.11) minus.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open Filter
open scoped BigOperators Topology ComplexConjugate

noncomputable section
private lemma exp_log_nat (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.log q:ℂ)) = (q:ℂ)^n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

private lemma R_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q:ℂ) = (R q:ℂ) := by
  have hroot : Complex.exp ((Real.log q:ℂ)/5) =
      ((q^((1:ℝ)/5):ℝ):ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    push_cast
    congr 1 <;> ring
  have hbase : Complex.exp (Real.log q:ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5 : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have he5 : Complex.exp (5*(Real.log q:ℂ)) = (q:ℂ)^5 := by
    simpa using (exp_log_nat q h0 5)
  have he4 : Complex.exp (4*(Real.log q:ℂ)) = (q:ℂ)^4 := by
    simpa using (exp_log_nat q h0 4)
  have he2 : Complex.exp (2*(Real.log q:ℂ)) = (q:ℂ)^2 := by
    simpa using (exp_log_nat q h0 2)
  have he3 : Complex.exp (3*(Real.log q:ℂ)) = (q:ℂ)^3 := by
    simpa using (exp_log_nat q h0 3)
  unfold ch1R
  rw [hroot,hbase,he5,he4,he2,he3]
  rw [R_product q h0 h1]
  unfold unit
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [poch_cast q (q^5) h5,poch_cast (q^4) (q^5) h5,
    poch_cast (q^2) (q^5) h5,poch_cast (q^3) (q^5) h5]
  simp only [Complex.ofReal_pow]
  unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  ring

private lemma E_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    eulerF (q:ℂ) = (E q:ℂ) := by
  have h := (poch_cast q q (by simpa only [abs_of_pos h0] using h1)).symm
  exact h

private lemma R_upper (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    R q ≤ q^((1:ℝ)/5) := by
  have ht := RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G
    q h0 h1
  have he := R_eq_of_tendsto ht
  rw [← he] at ht
  apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
  filter_upwards [] with n
  unfold rrApprox
  have hb := (RNotes.PartI.Chapter02.RRSmallBounds.tail_bounds q h0 h1 n 0).1
  calc
    _ ≤ q^((1:ℝ)/5)/1 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le _) (by norm_num) hb
    _ = _ := div_one _

private lemma eq_sq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2=b^2) : a=b := by
  calc
    a = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
    _ = Real.sqrt (b^2) := congrArg Real.sqrt h
    _ = b := Real.sqrt_sq hb

private lemma omega_value :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) =
      (-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I := by
  have harg : 2*(Real.pi:ℂ)*Complex.I/3 =
      ((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hc : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three] <;> ring
  have hs : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.sin_pi_sub,Real.sin_pi_div_three]
  rw [harg]
  calc
    _ = ((-1/2:ℝ):ℂ)+((Real.sqrt 3/2:ℝ):ℂ)*Complex.I := by
      apply Complex.ext
      · simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,hc]
      · simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,hs]
    _ = _ := by push_cast <;> ring

/-- `ch1SquareRoot` is the complex exponent `2⁻¹`. -/
private lemma root_eq_cpow (z : ℂ) :
    ch1SquareRoot z = z ^ ((2:ℂ)⁻¹) := by
  unfold ch1SquareRoot
  norm_num

private lemma root_sq (z : ℂ) : (ch1SquareRoot z)^2 = z := by
  rw [root_eq_cpow]
  simpa using Complex.cpow_ofNat_inv_pow z 2

private lemma root_re_nonneg (z : ℂ) : 0 ≤ (ch1SquareRoot z).re := by
  rw [root_eq_cpow, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private lemma root_re_pos_of_im_neg {z : ℂ} (hz : z.im < 0) :
    0 < (ch1SquareRoot z).re := by
  have hp2 := root_sq z
  have hnn := root_re_nonneg z
  rcases lt_or_eq_of_le hnn with h | h
  · exact h
  · exfalso
    have him : z.im = 0 := by
      calc z.im = ((ch1SquareRoot z)^2).im := by rw [hp2]
        _ = 2 * (ch1SquareRoot z).re * (ch1SquareRoot z).im := by
          simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
        _ = 0 := by rw [← h]; ring
    linarith

private lemma root_conj_of_im_neg {z : ℂ} (hz : z.im < 0) :
    ch1SquareRoot (conj z) = conj (ch1SquareRoot z) := by
  rw [root_eq_cpow, root_eq_cpow]
  have harg : z.arg ≠ Real.pi := by
    intro h
    have h2 := (Complex.arg_eq_pi_iff.mp h).2
    linarith
  have hc := Complex.conj_cpow z ((2:ℂ)⁻¹) harg
  rw [hc]
  rw [show conj ((2:ℂ)⁻¹) = ((2:ℂ)⁻¹) by rw [map_inv₀, Complex.conj_ofNat]]

private lemma root_mul_conj_of_im_neg {z : ℂ} (hz : z.im < 0) :
    ch1SquareRoot (z * conj z) =
      ch1SquareRoot z * conj (ch1SquareRoot z) := by
  set p := ch1SquareRoot z
  have hp2 := root_sq z
  have hre : 0 < p.re := root_re_pos_of_im_neg hz
  have hconj : ch1SquareRoot (conj z) = conj p := root_conj_of_im_neg hz
  have hp2z : p^2 = z := by simpa [p] using hp2
  have hx_re : 0 < (p * conj p).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg p.re, sq_nonneg p.im]
  have hcp : (conj p)^2 = conj z := by
    rw [← map_pow, hp2z]
  have hx_sq : (p * conj p)^2 = z * conj z := by
    rw [mul_pow, hp2z, hcp]
  have h := Complex.sq_cpow_two_inv hx_re
  rw [hx_sq] at h
  rw [root_eq_cpow]
  exact h

private lemma principalSum (z : ℂ) (hz : z.im < 0) :
    ch1SquareRoot z + ch1SquareRoot (conj z) =
      ch1SquareRoot (z + conj z + 2 * ch1SquareRoot (z * conj z)) := by
  set p := ch1SquareRoot z
  have hp2 := root_sq z
  have hre : 0 < p.re := root_re_pos_of_im_neg hz
  have hconj : ch1SquareRoot (conj z) = conj p := root_conj_of_im_neg hz
  have hprod : ch1SquareRoot (z * conj z) = p * conj p := root_mul_conj_of_im_neg hz
  have hp2z : p^2 = z := by simpa [p] using hp2
  have hx_re : 0 < (p + conj p).re := by
    rw [Complex.add_re, Complex.conj_re]
    linarith
  have hcp : (conj p)^2 = conj z := by rw [← map_pow, hp2z]
  have hpp : p * conj p = ch1SquareRoot (z * conj z) := hprod.symm
  have hx_sq : (p + conj p)^2 = z + conj z + 2 * ch1SquareRoot (z * conj z) := by
    calc (p + conj p)^2 = p^2 + 2*(p*conj p) + (conj p)^2 := by ring
      _ = z + 2*(p*conj p) + conj z := by rw [hp2z, hcp]
      _ = z + conj z + 2*ch1SquareRoot (z * conj z) := by rw [hpp]; ring
  have h := Complex.sq_cpow_two_inv hx_re
  rw [hx_sq] at h
  change p + ch1SquareRoot (conj z) =
    ch1SquareRoot (z + conj z + 2 * ch1SquareRoot (z * conj z))
  rw [hconj, root_eq_cpow]
  exact h.symm

private lemma root_ofReal_sq (x : ℝ) (hx : 0 < x) :
    ch1SquareRoot ((x^2 : ℝ) : ℂ) = (x : ℂ) := by
  rw [root_eq_cpow]
  have hsq : ((x:ℂ)^2) = ((x^2:ℝ):ℂ) := by push_cast; ring
  rw [← hsq]
  exact Complex.sq_cpow_two_inv (by simpa using hx)

private lemma omega_cube :
    (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^3 = 1 := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I 1 using 2
  ring

private lemma omega_sum :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 = -1 := by
  rw [omega_value]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private lemma omega_conj :
    conj (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)) =
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 := by
  rw [omega_value]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;>
    ring_nf <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private lemma C_identity (v rho T M Q : ℝ) (hv : 0 < v) (hT : 0 < T)
    (hT2 : T^2 = 1 - 8*v^5 - 4*rho*v^5) (hM : 0 < M)
    (hMQ : M^2 = T^2 * Q) (hMform : M = 1 - 12*v^5 - 8*(v^5)^2)
    (A : ℂ) (hA : A = (Q:ℂ)/(v:ℂ)^12) :
    2/(v:ℂ)^3 * ch1SquareRoot (1/(v:ℂ)^6 - 4*(rho:ℂ)/(v:ℂ) - 8/(v:ℂ)) -
      8*(1-(rho:ℂ)+2*(v:ℂ)^5) /
        ((v:ℂ) * ch1SquareRoot (1 - 8*(v:ℂ)^5 - 4*(rho:ℂ)*(v:ℂ)^5))
      = 2 * ch1SquareRoot A := by
  have hv3 : 0 < v^3 := pow_pos hv 3
  have hv6 : 0 < v^6 := pow_pos hv 6
  have h1 : ch1SquareRoot (1/(v:ℂ)^6 - 4*(rho:ℂ)/(v:ℂ) - 8/(v:ℂ))
      = ((T/v^3 : ℝ) : ℂ) := by
    have hR : (1/v^6 - 4*rho/v - 8/v : ℝ) = (T/v^3)^2 := by
      rw [div_pow, hT2]
      field_simp [hv.ne']
      ring
    have harg : (1/(v:ℂ)^6 - 4*(rho:ℂ)/(v:ℂ) - 8/(v:ℂ))
        = (((T/v^3)^2 : ℝ) : ℂ) := by
      exact_mod_cast hR
    rw [harg]
    exact root_ofReal_sq (T/v^3) (div_pos hT hv3)
  have h2 : ch1SquareRoot (1 - 8*(v:ℂ)^5 - 4*(rho:ℂ)*(v:ℂ)^5) = (T:ℂ) := by
    have harg : (1 - 8*(v:ℂ)^5 - 4*(rho:ℂ)*(v:ℂ)^5) = ((T^2 : ℝ) : ℂ) := by
      exact_mod_cast hT2.symm
    rw [harg]
    exact root_ofReal_sq T hT
  have hsqR : (M/(v^6*T))^2 = Q/v^12 := by
    rw [div_pow, hMQ]
    field_simp [hv.ne', hT.ne']
  have hroot : ch1SquareRoot A = ((M/(v^6*T) : ℝ) : ℂ) := by
    have harg : A = (((M/(v^6*T))^2 : ℝ) : ℂ) := by
      rw [hA, hsqR, Complex.ofReal_div, Complex.ofReal_pow]
    rw [harg]
    exact root_ofReal_sq _ (div_pos hM (mul_pos hv6 hT))
  have hρ : rho = (1 - 8*v^5 - T^2)/(4*v^5) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hT2
  have hCR : (2/v^3 * (T/v^3) - 8*(1-rho+2*v^5)/(v*T) : ℝ) = 2*(M/(v^6*T)) := by
    rw [hρ, hMform]
    field_simp [hv.ne', hT.ne']
    ring
  rw [h1, h2, hroot]
  exact_mod_cast hCR

lemma principalDifference (z : ℂ) (hz : z.im < 0) :
    ch1SquareRoot z - ch1SquareRoot (conj z) =
      -ch1SquareRoot (z + conj z - 2 * ch1SquareRoot (z * conj z)) := by
  set p := ch1SquareRoot z
  have hp2 : p^2 = z := by simpa [p] using root_sq z
  have hre : 0 < p.re := root_re_pos_of_im_neg hz
  have hconj : ch1SquareRoot (conj z) = conj p := root_conj_of_im_neg hz
  have hprod : ch1SquareRoot (z * conj z) = p * conj p := root_mul_conj_of_im_neg hz
  have him : p.im < 0 := by
    have hz_im : z.im = 2 * p.re * p.im := by
      calc z.im = (p^2).im := by rw [hp2]
        _ = 2 * p.re * p.im := by
          simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    nlinarith [hre, hz, hz_im]
  let t : ℝ := -2 * p.im
  have htpos : 0 < t := by dsimp only [t]; linarith
  have hpminus : p - conj p = -(t:ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, t] <;> ring
  have hcp2 : (conj p)^2 = conj z := by rw [← map_pow, hp2]
  have hrad : z + conj z - 2 * ch1SquareRoot (z * conj z) =
      (-(t:ℂ) * Complex.I)^2 := by
    rw [hprod]
    calc z + conj z - 2 * (p * conj p) = (p - conj p)^2 := by
          rw [← hp2, map_pow]; ring
      _ = (-(t:ℂ) * Complex.I)^2 := by rw [hpminus]
  have hrootneg : ch1SquareRoot (((-(t^2) : ℝ) : ℂ)) = (t:ℂ) * Complex.I := by
    rw [root_eq_cpow]
    have hx : (-(t^2) : ℝ) ≤ 0 := by nlinarith [sq_nonneg t]
    rw [Complex.ofReal_cpow_of_nonpos hx]
    rw [show (-↑(-(t^2) : ℝ) : ℂ) = (t:ℂ)^2 by push_cast; ring]
    rw [Complex.sq_cpow_two_inv (by simpa using htpos)]
    have hexp : Real.pi * Complex.I * (2:ℂ)⁻¹ = (Real.pi/2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  have hsq : (-(t:ℂ) * Complex.I)^2 = (((-(t^2) : ℝ) : ℂ)) := by
    rw [mul_pow]
    rw [show Complex.I^2 = (-1:ℂ) by rw [pow_two, Complex.I_mul_I]]
    push_cast
    ring
  rw [hconj, hrad, hpminus, hsq, hrootneg]
  ring

theorem lemma_1_10_1_p06 :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
      let qC : ℂ := q
      let v : ℂ := ch1R (3 * (Real.log q : ℂ))
      let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
      let A1 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega) / v
      let A2 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v
      let B : ℂ := 2 / v ^ 6 - 16 / v + 4 * rho / v
      let C : ℂ :=
        2 / v ^ 3 * ch1SquareRoot (1 / v ^ 6 - 4 * rho / v - 8 / v) -
          8 * (1 - rho + 2 * v ^ 5) /
            (v * ch1SquareRoot (1 - 8 * v ^ 5 - 4 * rho * v ^ 5))
      ch1SquareRoot A1 - ch1SquareRoot A2 = -ch1SquareRoot (B - C) := by
  refine ⟨1/100, by norm_num, by norm_num, ?_⟩
  intro q h0 hq
  have h1 : q < 1 := by linarith
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt q h0 h1 3 (by decide)
  have h150 : 0 < q^15 := pow_pos h0 15
  have h151 : q^15 < 1 := pow_lt q h0 h1 15 (by decide)
  let v : ℝ := R (q^3)
  have hvdef : v = R (q^3) := rfl
  clear_value v
  let rho : ℝ := E (q^3)^2/(q*E (q^15)^2)
  have hrhod : rho = E (q^3)^2/(q*E (q^15)^2) := rfl
  clear_value rho
  have hv : 0 < v := by rw [hvdef]; exact R_pos (q^3) h30 h31
  have hrho : 0 < rho := by
    rw [hrhod]
    exact div_pos (pow_pos (E_pos (q^3) h30 h31) 2)
      (mul_pos h0 (pow_pos (E_pos (q^15) h150 h151) 2))
  have hsmall : v^5 < 1/100 := by
    have hb := R_upper (q^3) h30 h31
    have hb' : v ≤ (q^3)^((1:ℝ)/5) := by rw [hvdef]; exact hb
    have hp := pow_le_pow_left₀ hv.le hb' 5
    rw [fifth_root (q^3) h30] at hp
    have hq3 : q^3 ≤ q := by
      calc
        q^3 = q^2*q := by ring
        _ ≤ 1*q := mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le h1.le) h0.le
        _ = q := one_mul _
    exact (hp.trans hq3).trans_lt hq
  have hdef : rho^3=1/v^5-v^5-11 := by
    have h := rr_fifth_real (q^3) h30 h31
    rw [show (q^3)^5=q^15 by ring] at h
    calc
      rho^3 = E (q^3)^6/(q^3*E (q^15)^6) := by rw [hrhod]; ring
      _ = _ := by rw [hvdef]; exact h.symm
  have hvlog : (3:ℂ)*(Real.log q:ℂ) = (Real.log (q^3):ℂ) := by
    rw [Real.log_pow]
    push_cast <;> ring
  have hvC : ch1R (3*(Real.log q:ℂ))=(v:ℂ) := by
    rw [hvlog, hvdef]
    exact R_bridge (q^3) h30 h31
  have hrhoC : eulerF ((q:ℂ)^3)^2/((q:ℂ)*eulerF ((q:ℂ)^15)^2)=(rho:ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,
      E_bridge (q^3) h30 h31,E_bridge (q^15) h150 h151]
    rw [hrhod]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  dsimp only
  rw [hvC,hrhoC]
  -- abbreviations in the complex expression
  let vc : ℂ := (v:ℂ)
  let rc : ℂ := (rho:ℂ)
  let omega : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
  let A1 : ℂ := 1/vc^6 - (8+4*rc*omega)/vc
  let A2 : ℂ := 1/vc^6 - (8+4*rc*omega^2)/vc
  let B : ℂ := 2/vc^6 - 16/vc + 4*rc/vc
  let C : ℂ :=
    2/vc^3 * ch1SquareRoot (1/vc^6 - 4*rc/vc - 8/vc) -
      8*(1-rc+2*vc^5)/(vc * ch1SquareRoot (1 - 8*vc^5 - 4*rc*vc^5))
  change ch1SquareRoot A1 - ch1SquareRoot A2 = -ch1SquareRoot (B - C)
  -- real parameters
  let t : ℝ := v^5
  let a : ℝ := 1 - 8*t
  let c : ℝ := 4*rho*t
  let Q : ℝ := a^2 + a*c + c^2
  let D : ℝ := a - c
  let M : ℝ := 1 - 12*t - 8*t^2
  let T : ℝ := Real.sqrt D
  have hTdef : T = Real.sqrt D := rfl
  clear_value T
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1/100 := by dsimp only [t]; exact hsmall
  have ht2 : t^2 < (1/100:ℝ)^2 := by nlinarith [ht, ht1]
  have hk3 : (rho*t)^3 = t^2*(1 - t^2 - 11*t) := by
    dsimp only [t]
    rw [mul_pow, hdef]
    field_simp [hv.ne'] <;> ring
  have hklt : rho*t < 1/20 := by
    have hupper : (rho*t)^3 ≤ t^2 := by
      rw [hk3]
      nlinarith [ht, ht2, sq_nonneg t]
    by_contra hn
    have hlow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) (le_of_not_gt hn) 3
    nlinarith [ht2, hlow]
  have hD : 0 < D := by dsimp only [D,a,c]; nlinarith [ht1, hklt]
  have hM : 0 < M := by dsimp only [M]; nlinarith [ht1, ht2]
  have hT : 0 < T := by rw [hTdef]; exact Real.sqrt_pos.2 hD
  have hT2 : T^2 = D := by rw [hTdef]; exact Real.sq_sqrt hD.le
  have hT2' : T^2 = 1 - 8*v^5 - 4*rho*v^5 := by
    rw [hT2]
  have hDQ : D*Q = M^2 := by
    have hzero : t*rho^3 + t^2 + 11*t - 1 = 0 := by
      dsimp only [t]
      rw [hdef]
      field_simp [hv.ne']
      ring
    have hpoly : D*Q - M^2 = -64*t^2*(t*rho^3 + t^2 + 11*t - 1) := by
      dsimp only [D,Q,M,a,c]
      ring
    nlinarith [hpoly, hzero]
  -- omega identities
  have hw : omega = (-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I := by
    dsimp only [omega]; exact omega_value
  have hω3 : omega^3 = 1 := by
    dsimp only [omega]; exact omega_cube
  have hωsum : omega + omega^2 = -1 := by
    dsimp only [omega]; exact omega_sum
  have hconjω : conj omega = omega^2 := by
    dsimp only [omega]; exact omega_conj
  -- forms of A1, A2, B
  have hA1form : A1 = ((a:ℂ) - (c:ℂ)*omega)/(v:ℂ)^6 := by
    dsimp only [A1, vc, rc, a, c, t]
    field_simp [show (v:ℂ) ≠ 0 by exact_mod_cast hv.ne']
    push_cast
    ring
  have hA2form : A2 = ((a:ℂ) - (c:ℂ)*omega^2)/(v:ℂ)^6 := by
    dsimp only [A2, vc, rc, a, c, t]
    field_simp [show (v:ℂ) ≠ 0 by exact_mod_cast hv.ne']
    push_cast
    ring
  have hBform : B = (2*(a:ℂ) + (c:ℂ))/(v:ℂ)^6 := by
    dsimp only [B, vc, rc, a, c, t]
    field_simp [show (v:ℂ) ≠ 0 by exact_mod_cast hv.ne']
    push_cast
    ring
  have hsum : A1 + A2 = B := by
    rw [hA1form, hA2form, hBform]
    field_simp [show (v:ℂ) ≠ 0 by exact_mod_cast hv.ne']
    linear_combination (-(c:ℂ)) * hωsum
  have hconjA : A2 = conj A1 := by
    rw [hA1form, hA2form]
    simp only [map_div₀, map_sub, map_mul, map_pow, Complex.conj_ofReal]
    rw [hconjω]
  have himA1 : A1.im < 0 := by
    rw [hA1form, hw]
    have hvc6 : ((v:ℂ)^6) = ((v^6:ℝ):ℂ) := by push_cast; ring
    rw [hvc6]
    rw [Complex.div_ofReal_im]
    have hnum : (↑a - ↑c * (-1/2 + ↑(Real.sqrt 3)/2 * Complex.I)).im
        = -(c * Real.sqrt 3 / 2) := by
      simp [Complex.mul_im, Complex.sub_im]
      ring
    rw [hnum]
    have hcpos : 0 < c := by dsimp only [c]; positivity
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hv6 : 0 < v^6 := by positivity
    have hpos : 0 < c * Real.sqrt 3 / 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hv6
  have hnum : ((a:ℂ) - (c:ℂ)*omega) * ((a:ℂ) - (c:ℂ)*omega^2) = (Q:ℂ) := by
    calc ((a:ℂ) - (c:ℂ)*omega) * ((a:ℂ) - (c:ℂ)*omega^2)
        = (a:ℂ)^2 - (a:ℂ)*(c:ℂ)*(omega+omega^2) + (c:ℂ)^2*omega^3 := by ring
      _ = (a:ℂ)^2 - (a:ℂ)*(c:ℂ)*(-1) + (c:ℂ)^2*1 := by rw [hωsum, hω3]
      _ = (Q:ℂ) := by dsimp only [Q]; push_cast; ring
  have hprod : A1 * A2 = (Q:ℂ)/(v:ℂ)^12 := by
    rw [hA1form, hA2form]
    rw [div_mul_div_comm]
    rw [hnum]
    rw [show (v:ℂ)^6 * (v:ℂ)^6 = (v:ℂ)^12 by ring]
  have hC : C = 2 * ch1SquareRoot (A1*A2) := by
    dsimp only [C, vc, rc]
    exact C_identity v rho T M Q hv hT hT2' hM
      (by rw [hT2]; exact hDQ.symm) (by dsimp only [M,t]) (A1*A2) hprod

  have hps := principalDifference A1 himA1
  rw [← hconjA, hsum] at hps
  rw [← hC] at hps
  exact hps

end

end RamanujanLostNotebook.PartI


