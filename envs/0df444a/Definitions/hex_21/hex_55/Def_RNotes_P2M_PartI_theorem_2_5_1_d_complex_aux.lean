-- Prove2me | Definitions.hex_21.hex_55.Def_RNotes_P2M_PartI_theorem_2_5_1_d_complex_aux
-- name    : RNotes_P2M_PartI_theorem_2_5_1_d_complex_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:30:06.836534+00:00
-- url     : https://prove2.me/theorems/2155c504-6c7f-5330-90fe-8f67679b6d50
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_2_5_1_d_complex_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_2_5_1_d_complex_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_2_5_1_d_complex_aux of the rnote repository at d8d674d3.

import Mathlib
import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_af.hex_7c.Def_RNotes_PartI_Chapter02_T2Algebra

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open RNotes
open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic
open RNotes.PartI.Chapter03.RRDegreeTwoLattice

namespace RNotes.P2M.PartI

/-! Complex copy of `T2Algebra.etaPoly`. -/
noncomputable def etaPolyC (P Q : ℂ) : ℂ :=
  P^4*Q^4+25*P^2*Q^2-Q^6+4*P*Q^5+4*P^5*Q-P^6

/-- Complex copy of `T2Algebra.cross`. -/
def crossC (u v : ℂ) : ℂ := v-u^2-u*v^3-u^3*v^2

/-- Complex copy of `T2Algebra.crossMultiplier`. -/
def crossMultiplierC (u v : ℂ) : ℂ :=
    u^9*(v^4) +
    u^8*(-4*v^5  + 2*v^4  + 4*v^3 -v^2) +
    u^7*(-v^8 -4*v^7 -2*v^6 -13*v^5 -6*v^4  + 16*v^3 -4*v^2) +
    u^6*(-4*v^8 -16*v^7 -3*v^6  + 14*v^5 -12*v^4  + 3*v^3 -2*v^2) +
    u^5*(v^9  + 2*v^8 -6*v^7 -12*v^6  + 28*v^5  + 28*v^4 -14*v^3 -13*v^2  + 4*v) +
    u^4*(4*v^8  + 13*v^7 -14*v^6 -28*v^5  + 28*v^4  + 12*v^3 -6*v^2 -2*v  + 1) +
    u^3*(-2*v^7 -3*v^6 -12*v^5 -14*v^4 -3*v^3  + 16*v^2 -4*v) +
    u^2*(4*v^7  + 16*v^6  + 6*v^5 -13*v^4  + 2*v^3 -4*v^2  + v) +
    u*(-v^7 -4*v^6  + 2*v^5  + 4*v^4) +
    (-v^5)

/-- Complex copy of `T2Algebra.cleared_cross_certificate`. -/
theorem cleared_cross_certificateC (u v : ℂ) :
    let p := 1-u-u^2
    let q := 1-v-v^2
    u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
      4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 =
        crossC u v * crossMultiplierC u v := by
  simp only [crossC, crossMultiplierC]
  ring

/-- Complex copy of `T2Algebra.etaPoly_of_cross`. -/
theorem etaPoly_of_crossC (u v P Q : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hP : P=1/u-1-u) (hQ : Q=1/v-1-v)
    (hc : crossC u v=0) : etaPolyC P Q=0 := by
  have hp : P=(1-u-u^2)/u := by
    rw [hP]
    field_simp [hu] <;> ring
  have hq : Q=(1-v-v^2)/v := by
    rw [hQ]
    field_simp [hv] <;> ring
  let p := 1-u-u^2
  let q := 1-v-v^2
  have hcleared : u^6*v^6*etaPolyC P Q =
      u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
        4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 := by
    rw [hp,hq]
    dsimp only [p,q]
    unfold etaPolyC
    field_simp [hu,hv] <;> ring
  have hcert := cleared_cross_certificateC u v
  change u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
      4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 =
        crossC u v * crossMultiplierC u v at hcert
  have hz : u^6*v^6*etaPolyC P Q=0 := by
    rw [hcleared,hcert,hc,zero_mul]
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))

/-- Complex copy of `T2Algebra.quartic_of_eta`. -/
theorem quartic_of_etaC (t s P Q : ℂ)
    (ht : t ≠ 0) (hs : s ≠ 0)
    (hP : P=s/t) (hQ : Q=s/t^2)
    (hM : etaPolyC P Q=0) :
    s^4-(1-4*t-4*t^5+t^6)*s^2+25*t^6=0 := by
  have h : t^12*etaPolyC P Q =
      s^4*(s^4-(1-4*t-4*t^5+t^6)*s^2+25*t^6) := by
    rw [hP,hQ]
    unfold etaPolyC
    field_simp [ht] <;> ring
  rw [hM,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs)

end RNotes.P2M.PartI

namespace RNotes.P2M.PartI

/-! Complex product identities for `pairC`, from `qPochhammerInfinity_even_odd`
and `qPochhammerInfinity_mul_neg`. -/

theorem pairC_ne (q : ℂ) (hq : ‖q‖ < 1) (N j : ℕ) (hj : j ≠ 0) (hjN : N - j ≠ 0) :
    pairC q 1 N j ≠ 0 := by
  have hN : ‖q^N‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hjn : ‖q^j‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hj
  have hjN' : ‖q^(N-j)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hjN
  unfold pairC
  simp only [one_mul]
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (q^j) (q^N) hjn hN)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (q^(N-j)) (q^N) hjN' hN)

theorem pairC_mul1 (q : ℂ) (hq : ‖q‖ < 1) :
    pairC q 1 5 1 * pairC q (-1) 5 1 = pairC q 1 10 2 := by
  have h5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold pairC
  norm_num only [one_mul, neg_one_mul, pow_one, show (5:ℕ)-1=4 by norm_num,
    show (10:ℕ)-2=8 by norm_num]
  have h1 := qPochhammerInfinity_mul_neg q (q^5) h5
  have h2 := qPochhammerInfinity_mul_neg (q^4) (q^5) h5
  calc
    qPochhammerInfinity q (q^5) * qPochhammerInfinity (q^4) (q^5) *
        (qPochhammerInfinity (-q) (q^5) * qPochhammerInfinity (-q^4) (q^5))
        = (qPochhammerInfinity q (q^5) * qPochhammerInfinity (-q) (q^5)) *
          (qPochhammerInfinity (q^4) (q^5) * qPochhammerInfinity (-q^4) (q^5)) := by ring
    _ = qPochhammerInfinity (q^2) (q^10) * qPochhammerInfinity (q^8) (q^10) := by
      rw [h1, h2, show (q^5)^2 = q^10 by ring, show (q^4)^2 = q^8 by ring]

theorem pairC_mul2 (q : ℂ) (hq : ‖q‖ < 1) :
    pairC q 1 5 2 * pairC q (-1) 5 2 = pairC q 1 10 4 := by
  have h5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold pairC
  norm_num only [one_mul, neg_one_mul, show (5:ℕ)-2=3 by norm_num,
    show (10:ℕ)-4=6 by norm_num]
  have h1 := qPochhammerInfinity_mul_neg (q^2) (q^5) h5
  have h2 := qPochhammerInfinity_mul_neg (q^3) (q^5) h5
  calc
    qPochhammerInfinity (q^2) (q^5) * qPochhammerInfinity (q^3) (q^5) *
        (qPochhammerInfinity (-q^2) (q^5) * qPochhammerInfinity (-q^3) (q^5))
        = (qPochhammerInfinity (q^2) (q^5) * qPochhammerInfinity (-q^2) (q^5)) *
          (qPochhammerInfinity (q^3) (q^5) * qPochhammerInfinity (-q^3) (q^5)) := by ring
    _ = qPochhammerInfinity (q^4) (q^10) * qPochhammerInfinity (q^6) (q^10) := by
      rw [h1, h2, show (q^5)^2 = q^10 by ring, show (q^2)^2 = q^4 by ring,
        show (q^3)^2 = q^6 by ring]

theorem pairC_split1 (q : ℂ) (hq : ‖q‖ < 1) :
    pairC q 1 5 1 = pairC q 1 10 1 * pairC q 1 10 4 := by
  have h5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold pairC
  norm_num only [one_mul, pow_one, show (5:ℕ)-1=4 by norm_num,
    show (10:ℕ)-1=9 by norm_num, show (10:ℕ)-4=6 by norm_num]
  rw [qPochhammerInfinity_even_odd q (q^5) h5,
    qPochhammerInfinity_even_odd (q^4) (q^5) h5]
  rw [show (q^5)^2 = q^10 by ring, show q*q^5 = q^6 by ring,
    show q^4*q^5 = q^9 by ring]
  ring

theorem pairC_split2 (q : ℂ) (hq : ‖q‖ < 1) :
    pairC q 1 5 2 = pairC q 1 10 2 * pairC q 1 10 3 := by
  have h5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold pairC
  norm_num only [one_mul, show (5:ℕ)-2=3 by norm_num,
    show (10:ℕ)-2=8 by norm_num, show (10:ℕ)-3=7 by norm_num]
  rw [qPochhammerInfinity_even_odd (q^2) (q^5) h5,
    qPochhammerInfinity_even_odd (q^3) (q^5) h5]
  rw [show (q^5)^2 = q^10 by ring, show q^2*q^5 = q^7 by ring,
    show q^3*q^5 = q^8 by ring]
  ring

/-- Complex cleared product certificate from `latticeC`. -/
theorem pairC_certificate (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (pairC q 1 10 3 * pairC q 1 10 4 - q * pairC q 1 10 1 * pairC q 1 10 2) *
        (pairC q 1 5 2)^2 * pairC q 1 10 2 =
      (pairC q 1 10 3 * pairC q 1 10 4 + q * pairC q 1 10 1 * pairC q 1 10 2) *
        (pairC q 1 5 1)^2 * pairC q 1 10 4 := by
  have h10 : ‖q^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hA : pairC q 1 5 1 ≠ 0 := pairC_ne q hq 5 1 (by norm_num) (by norm_num)
  have hB : pairC q 1 5 2 ≠ 0 := pairC_ne q hq 5 2 (by norm_num) (by norm_num)
  have he10 : eC q 10 ≠ 0 := by
    unfold eC
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one (q^10) (q^10) h10 h10
  have hminus := latticeC q (-1) hq0 hq (Or.inr rfl)
  have hplus := latticeC q 1 hq0 hq (Or.inl rfl)
  norm_num only [neg_neg, neg_one_mul] at hminus hplus
  have hminus' : eC q 5 ^ 2 * pairC q 1 5 1 * pairC q (-1) 5 2 =
      eC q 10 ^ 2 * (pairC q 1 10 3 * pairC q 1 10 4 - q * pairC q 1 10 1 * pairC q 1 10 2) := by
    simpa only [sub_eq_add_neg, neg_mul] using hminus
  have hplus' : eC q 5 ^ 2 * pairC q (-1) 5 1 * pairC q 1 5 2 =
      eC q 10 ^ 2 * (pairC q 1 10 3 * pairC q 1 10 4 + q * pairC q 1 10 1 * pairC q 1 10 2) := by
    simpa only [one_mul] using hplus
  exact clearedProductCertificate q (pairC q 1 5 1) (pairC q 1 5 2)
    (pairC q 1 10 2) (pairC q 1 10 4) (pairC q 1 10 1) (pairC q 1 10 3)
    (pairC q (-1) 5 1) (pairC q (-1) 5 2) (eC q 5) (eC q 10)
    hA hB he10 (pairC_mul1 q hq) (pairC_mul2 q hq) hminus' hplus'

/-- Complex copy of `RRDegreeTwoLattice.degreeTwo_of_certificate`. -/
theorem degreeTwo_of_certificateC
    (q r A B C D E F : ℂ)
    (hr : r^5=q)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0)
    (hA : A=E*D) (hBC : B=C*F)
    (hc : (F*D-q*E*C)*B^2*C=(F*D+q*E*C)*A^2*D) :
    (r^2*C/D)*(1-(r*A/B)*(r^2*C/D)^2)=(r*A/B)^2*(1+(r*A/B)*(r^2*C/D)^2) := by
  have hrel : C*B^2*(1-q*E*C/(F*D)) =
      A^2*D*(1+q*E*C/(F*D)) := by
    calc
      _ = ((F*D-q*E*C)*B^2*C)/(F*D) := by
        field_simp [hF,hD] <;> ring
      _ = ((F*D+q*E*C)*A^2*D)/(F*D) := by rw [hc]
      _ = _ := by field_simp [hF,hD] <;> ring
  have hk : (r*A/B)*(r^2*C/D)^2=q*E*C/(F*D) := by
    rw [hA,hBC,← hr]
    field_simp [hC,hD,hF] <;> ring
  rw [hk]
  generalize q*E*C/(F*D) = k at hrel ⊢
  calc
    _ = r^2*(C*B^2*(1-k))/(B^2*D) := by
      field_simp [hB,hD] <;> ring
    _ = r^2*(A^2*D*(1+k))/(B^2*D) := by rw [hrel]
    _ = _ := by field_simp [hB,hD] <;> ring

/-- The complex crossed RR relation for the two `pairC` ratios. -/
theorem crossC_rr (q r : ℂ) (hr : r^5 = q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    crossC (r * pairC q 1 5 1 / pairC q 1 5 2)
      (r^2 * pairC q 1 10 2 / pairC q 1 10 4) = 0 := by
  have hB : pairC q 1 5 2 ≠ 0 := pairC_ne q hq 5 2 (by norm_num) (by norm_num)
  have hC : pairC q 1 10 2 ≠ 0 := pairC_ne q hq 10 2 (by norm_num) (by norm_num)
  have hD : pairC q 1 10 4 ≠ 0 := pairC_ne q hq 10 4 (by norm_num) (by norm_num)
  have hF : pairC q 1 10 3 ≠ 0 := pairC_ne q hq 10 3 (by norm_num) (by norm_num)
  have hc := pairC_certificate q hq0 hq
  have hcross := degreeTwo_of_certificateC q r (pairC q 1 5 1) (pairC q 1 5 2)
    (pairC q 1 10 2) (pairC q 1 10 4) (pairC q 1 10 1) (pairC q 1 10 3)
    hr hB hC hD hF (pairC_split1 q hq) (pairC_split2 q hq) hc
  unfold crossC
  linear_combination hcross

end RNotes.P2M.PartI


