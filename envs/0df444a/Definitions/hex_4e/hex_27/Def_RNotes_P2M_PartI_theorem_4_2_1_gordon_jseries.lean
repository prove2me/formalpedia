-- Prove2me | Definitions.hex_4e.hex_27.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_jseries
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_jseries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:11:36.355688+00:00
-- url     : https://prove2.me/theorems/4e27b51e-3fcc-52f1-8506-1081bd6deae3
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_jseries
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_jseries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_jseries of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_33.hex_07.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_biseries
import Definitions.hex_d4.hex_a1.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_tail
import Definitions.hex_60.hex_ab.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_freq

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package D: the specialized Andrews series.

`J_{k,i} = ∑_{r≥0} (-1)^r x^{kr} q^{E_{k,i}(r)} D_r T_r (1 - x^i q^{(2r+1)i})`,
with `E_{k,i}(r) = kr^2 + (k+1-i)r + C(r,2)`.
-/
namespace RamanujanLostNotebook.PartI
open PowerSeries
open scoped BigOperators

noncomputable section

/-- The exponent `E_{k,i}(r) = kr^2 + (k+1-i)r + C(r,2)`. -/
def gordonExponent (k i r : ℕ) : ℕ := k*r^2 + (k+1-i)*r + Nat.choose r 2

/-- Lemma 23: bounds on the exponent. -/
theorem gordonExponent_bounds (k i r : ℕ) (hk : 1 ≤ k) (hi : i ≤ k) :
    k*r ≤ gordonExponent k i r ∧
    k*r + i ≤ gordonExponent k i r + (2*r+1)*i := by
  have hr : r ≤ r^2 := by nlinarith [Nat.zero_le r]
  have hkr : k*r ≤ k*r^2 := Nat.mul_le_mul_left k hr
  constructor
  · unfold gordonExponent
    nlinarith [Nat.zero_le ((k+1-i)*r), Nat.zero_le (Nat.choose r 2), hkr]
  · unfold gordonExponent
    nlinarith [Nat.zero_le ((k+1-i)*r), Nat.zero_le (Nat.choose r 2), hkr]

/-- Lemma 23 (identity): `E_{k,i-1}(r) = E_{k,i}(r) + r`, valid for `1 ≤ i ≤ k+1`. -/
theorem gordonExponent_pred (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    gordonExponent k (i-1) r = gordonExponent k i r + r := by
  unfold gordonExponent
  have h : k + 1 - (i - 1) = (k + 1 - i) + 1 := by omega
  rw [h]
  ring

/-- The monomial `x^a q^b`. -/
def xqMonomial (a b : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ))^a * PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^b)

/-- The `r`-th summand of the specialized Andrews series. -/
def gordonJTerm (k i r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r) *
  (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
   PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r)) *
   PowerSeries.C (D r) * T r * (1 - xqMonomial i ((2*r+1)*i)))

/-- Lemma 24 (local finiteness): `[x^m] J_{k,i,r} = 0` for `r > m`. -/
theorem gordonJTerm_coeff_zero (k i r m : ℕ) (hk : 1 ≤ k) (h : m < r) :
    (PowerSeries.coeff m) (gordonJTerm k i r) = 0 := by
  unfold gordonJTerm
  rw [PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by
    have : r ≤ k*r := Nat.le_mul_of_pos_left r (by omega)
    omega)]

/-- The specialized Andrews series `J_{k,i} = ∑_{r≥0} J_{k,i,r}`. -/
def gordonJ (k i : ℕ) : PowerSeries (PowerSeries ℤ) :=
  lfSum (gordonJTerm k i)

/-- Lemma 25 (boundary, i=0): `J_{k,0} = 0`. -/
theorem gordonJ_zero (k : ℕ) : gordonJ k 0 = 0 := by
  unfold gordonJ
  have h : gordonJTerm k 0 = fun _ => 0 := by
    funext r
    unfold gordonJTerm xqMonomial
    simp
  rw [h, lfSum_zero]

/-- Lemma 25 (boundary, x=0): `[x^0] J_{k,i} = 1` for `1 ≤ i`. -/
theorem gordonJ_coeff_zero (k i : ℕ) (hi : 1 ≤ i) :
    (PowerSeries.coeff 0) (gordonJ k i) = 1 := by
  unfold gordonJ
  rw [lfSum_coeff]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  unfold gordonJTerm xqMonomial
  simp [gordonExponent, D_zero, T]
  omega

/-- The `U` summand in Lemma 26. -/
def gordonUTerm (k i r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r) *
  (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
   PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r)) *
   PowerSeries.C (D r) * T r * (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^r)))

/-- The `V` summand in Lemma 26. -/
def gordonVTerm (k i r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
  (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
   PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1)) *
   PowerSeries.C (D r) * T r * (1 - xqPow r))

/-- Lemma 26: `J_{k,i,r} - J_{k,i-1,r} = U_{i,r} + V_{i,r}`. -/
theorem gordonJTerm_difference_factor (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonJTerm k i r - gordonJTerm k (i-1) r = gordonUTerm k i r + gordonVTerm k i r := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hp : gordonExponent k j r = gordonExponent k (j+1) r + r := by
    have h := gordonExponent_pred k (j+1) r hi (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  have e1 : k*r + (j+1) - 1 = k*r + j := by omega
  have e2 : gordonExponent k (j+1) r + 2*(j+1)*r - r + (j+1) - 1
      = gordonExponent k (j+1) r + 2*(j*r) + r + j := by
    have h2 : 2*(j+1)*r = 2*(j*r) + 2*r := by ring
    rw [h2]
    omega
  unfold gordonJTerm gordonUTerm gordonVTerm xqMonomial xqPow
  rw [e1, e2, Nat.add_sub_cancel, hp]
  simp only [map_pow, map_mul, map_sub, map_one]
  ring

/-- Lemma 27, exponent identity (4.20). -/
theorem gordonExponent_positive (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i r + 2*i*r - r + i - 1 = k*r + gordonExponent k (k-i+1) r + i - 1 := by
  have hmain : gordonExponent k i r + 2*i*r
      = (k*r + gordonExponent k (k-i+1) r) + r := by
    have hkey : (k+1-i)*r + i*r = (k+1)*r := by
      rw [← Nat.add_mul]
      congr 1
      omega
    unfold gordonExponent
    have hsub : k + 1 - (k - i + 1) = i := by omega
    rw [hsub]
    nlinarith [hkey]
  have hstep : gordonExponent k i r + 2*i*r - r = k*r + gordonExponent k (k-i+1) r := by
    rw [hmain, Nat.add_sub_cancel]
  omega

/-- The positive part of the `r`-th summand of `J_{k,j}`. -/
def gordonJTermPos (k j r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r) *
  (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
   PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r)) *
   PowerSeries.C (D r) * T r)

/-- The negative part of the `r`-th summand of `J_{k,j}`. -/
def gordonJTermNeg (k j r : ℕ) : PowerSeries (PowerSeries ℤ) :=
  gordonJTermPos k j r * xqMonomial j ((2*r+1)*j)

/-- The `r`-th summand splits into its positive and negative parts. -/
theorem gordonJTerm_eq_pos_sub_neg (k j r : ℕ) :
    gordonJTerm k j r = gordonJTermPos k j r - gordonJTermNeg k j r := by
  simp only [gordonJTerm, gordonJTermNeg, gordonJTermPos]
  ring

/-- `xqPow 0 = xq`. -/
theorem xqPow_zero : xqPow 0 =
    (PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
      PowerSeries.C (PowerSeries.X : PowerSeries ℤ) := by
  unfold xqPow
  simp

/-- `σ` fixes constants. -/
theorem xqSubst_C (f : PowerSeries ℤ) :
    xqSubst (PowerSeries.C f) = PowerSeries.C f := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, PowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp [hm]

/-- `σ` applied to the positive part. -/
theorem xqSubst_gordonJTermPos (k j r : ℕ) :
    xqSubst (gordonJTermPos k j r) =
      (xqPow 0)^(k*r) *
      (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
       PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r)) *
       PowerSeries.C (D r) * T (r+1)) := by
  unfold gordonJTermPos
  rw [xqSubst_X_pow_mul, xqPow_zero]
  congr 1
  rw [xqSubst_mul, xqSubst_mul, xqSubst_mul]
  rw [xqSubst_C, xqSubst_C, xqSubst_C, xqSubst_tail]

/-- The monomial part of Lemma 27. -/
theorem gordonV_monomial (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1))
    = (xqPow 0)^(i-1) * (xqPow 0)^(k*r) *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k (k-i+1) r)) := by
  have hexp := gordonExponent_positive k i r hi hik
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [hexp,
    show k*r + (j+1) - 1 = k*r + j by omega,
    show k*r + gordonExponent k (k-(j+1)+1) r + (j+1) - 1
        = k*r + gordonExponent k (k-(j+1)+1) r + j by omega,
    Nat.add_sub_cancel]
  unfold xqPow
  simp only [map_pow, map_mul, zero_add, pow_one, pow_add, mul_pow]
  ring

/-- Lemma 27: `V_{i,r}` is the positive summand of `(xq)^{i-1} σ(J_{k,j,r})`. -/
theorem gordonJTerm_positive_match (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonVTerm k i r = (xqPow 0)^(i-1) * xqSubst (gordonJTermPos k (k-i+1) r) := by
  rw [xqSubst_gordonJTermPos]
  have htail : T r * (1 - xqPow r) = T (r+1) := by
    rw [mul_comm]
    exact one_sub_xq_mul_tail r
  unfold gordonVTerm
  calc
    (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1)) *
         PowerSeries.C (D r) * T r * (1 - xqPow r))
      = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1)) *
         PowerSeries.C (D r) * (T r * (1 - xqPow r))) := by ring
    _ = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1)) *
         PowerSeries.C (D r) * T (r+1)) := by rw [htail]
    _ = ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r+i-1) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + 2*i*r - r + i - 1))) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T (r+1)) := by ring
    _ = ((xqPow 0)^(i-1) * (xqPow 0)^(k*r) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k (k-i+1) r))) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T (r+1)) := by
          rw [gordonV_monomial k i r hi hik]
    _ = (xqPow 0)^(i-1) *
        ((xqPow 0)^(k*r) *
         (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k (k-i+1) r)) *
          PowerSeries.C (D r) * T (r+1))) := by ring

/-! ## Lemma 28: the negative summand -/

/-- Lemma 28, exponent identity (4.22), subtraction-free form. -/
theorem gordonExponent_negative_add (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i (r+1) + 1 =
      k*r + gordonExponent k (k-i+1) r + i + 2*(r+1)*(k-i+1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = i + t := ⟨k - i, by omega⟩
  have hsub : i + t + 1 - (i + t - i + 1) = i := by omega
  have hsub2 : i + t - i + 1 = t + 1 := by omega
  have hsub3 : i + t + 1 - i = t + 1 := by omega
  unfold gordonExponent
  rw [hsub, hsub2, hsub3]
  have hchoose : Nat.choose (r+1) 2 = Nat.choose r 2 + r := by
    rw [Nat.choose_succ_succ]
    simp [add_comm]
  have hsq : (r+1)^2 = r^2 + 2*r + 1 := by ring
  rw [hchoose, hsq]
  ring

/-- Lemma 28, exponent identity (4.22). -/
theorem gordonExponent_negative (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i (r+1) =
      k*r + gordonExponent k (k-i+1) r + i - 1 + 2*(r+1)*(k-i+1) := by
  have h := gordonExponent_negative_add k i r hi hik
  omega

/-- Lemma 28, boundary: `U_{i,0} = 0`. -/
theorem gordonUTerm_zero (k i : ℕ) : gordonUTerm k i 0 = 0 := by
  unfold gordonUTerm
  simp [gordonExponent]

/-- `σ` applied to the monomial `x^a q^b`. -/
theorem xqSubst_xqMonomial (a b : ℕ) :
    xqSubst (xqMonomial a b) =
      (xqPow 0)^a * PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^b) := by
  unfold xqMonomial
  rw [xqSubst_X_pow_mul, xqSubst_C, xqPow_zero]

/-- `σ` applied to the negative part. -/
theorem xqSubst_gordonJTermNeg (k j r : ℕ) :
    xqSubst (gordonJTermNeg k j r) =
      (xqPow 0)^(k*r+j) *
      (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
       PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r + (2*r+1)*j)) *
       PowerSeries.C (D r) * T (r+1)) := by
  unfold gordonJTermNeg
  rw [xqSubst_mul, xqSubst_gordonJTermPos, xqSubst_xqMonomial]
  calc
    (xqPow 0)^(k*r) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r)) *
         PowerSeries.C (D r) * T (r+1)) *
      ((xqPow 0)^j * PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^((2*r+1)*j)))
      = ((xqPow 0)^(k*r) * (xqPow 0)^j) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         (PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r)) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^((2*r+1)*j))) *
         PowerSeries.C (D r) * T (r+1)) := by ring
    _ = (xqPow 0)^(k*r+j) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r + (2*r+1)*j)) *
         PowerSeries.C (D r) * T (r+1)) := by
          rw [← pow_add, ← map_mul, ← pow_add]

/-- The monomial part of Lemma 28. -/
theorem gordonU_monomial (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*(r+1)) *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i (r+1)))
    = (xqPow 0)^(i-1) * (xqPow 0)^(k*r+(k-i+1)) *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k (k-i+1) r + (2*r+1)*(k-i+1))) := by
  have hexp := gordonExponent_negative k i r hi hik
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj' : k - (j+1) + 1 = k - j := by omega
  rw [hexp, hj']
  rw [show k*(r+1) = k*r + (k-j) + j by
        have : k*(r+1) = k*r + k := by ring
        rw [this]; omega,
    show k*r + gordonExponent k (k-j) r + (j+1) - 1 + 2*(r+1)*(k-j)
        = k*r + gordonExponent k (k-j) r + j + 2*(r+1)*(k-j) by omega]
  rw [Nat.add_sub_cancel, ← pow_add, xqPow_zero]
  simp only [map_pow, map_mul, zero_add, pow_one, pow_add, mul_pow]
  ring

/-- Lemma 28: `U_{i,r+1}` is the negative summand of `(xq)^{i-1} σ(J_{k,j,r})`. -/
theorem gordonJTerm_negative_reindex (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonUTerm k i (r+1) =
      -((xqPow 0)^(i-1) * xqSubst (gordonJTermNeg k (k-i+1) r)) := by
  rw [xqSubst_gordonJTermNeg]
  have hsign : PowerSeries.C (PowerSeries.C ((-1 : ℤ)^(r+1)))
      = - PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) := by
    rw [show (-1 : ℤ)^(r+1) = -((-1 : ℤ)^r) by ring]
    simp
  have hD : PowerSeries.C (D (r+1)) *
        (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1)))
      = PowerSeries.C (D r) := by
    have h := congrArg PowerSeries.C (qFactorialInv_step r)
    simp only [map_mul, map_sub, map_one] at h
    simpa [mul_comm] using h
  unfold gordonUTerm
  calc
    (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*(r+1)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^(r+1))) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i (r+1))) *
         PowerSeries.C (D (r+1)) * T (r+1) *
           (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1))))
      = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*(r+1)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^(r+1))) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i (r+1))) *
         (PowerSeries.C (D (r+1)) *
           (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(r+1)))) * T (r+1)) := by ring
    _ = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*(r+1)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^(r+1))) *
         PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i (r+1))) *
         PowerSeries.C (D r) * T (r+1)) := by rw [hD]
    _ = ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*(r+1)) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i (r+1)))) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^(r+1))) *
         PowerSeries.C (D r) * T (r+1)) := by ring
    _ = -((xqPow 0)^(i-1) *
        ((xqPow 0)^(k*r+(k-i+1)) *
         (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k (k-i+1) r + (2*r+1)*(k-i+1))) *
          PowerSeries.C (D r) * T (r+1)))) := by
          rw [gordonU_monomial k i r hi hik, hsign]
          ring

/-! ## Lemma 29: the recurrence -/

/-- `lfSum` is additive. -/
theorem lfSum_sub (A B : ℕ → PowerSeries (PowerSeries ℤ)) :
    lfSum (fun r => A r - B r) = lfSum A - lfSum B := by
  apply PowerSeries.ext
  intro m
  rw [lfSum_coeff, map_sub, lfSum_coeff, lfSum_coeff]
  simp_rw [map_sub]
  rw [Finset.sum_sub_distrib]

/-- `σ` preserves subtraction. -/
theorem xqSubst_sub (F G : PowerSeries (PowerSeries ℤ)) :
    xqSubst (F - G) = xqSubst F - xqSubst G := by
  rw [sub_eq_add_neg, xqSubst_add, xqSubst_neg, sub_eq_add_neg]

/-- `σ` commutes with `lfSum`. -/
theorem xqSubst_lfSum (A : ℕ → PowerSeries (PowerSeries ℤ)) :
    xqSubst (lfSum A) = lfSum (fun r => xqSubst (A r)) := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, lfSum_coeff, lfSum_coeff]
  simp_rw [xqSubst_coeff]
  rw [Finset.mul_sum]

/-- Multiplying a locally finite sum on the left. -/
theorem lfSum_mul_left (c : PowerSeries (PowerSeries ℤ)) (A : ℕ → PowerSeries (PowerSeries ℤ))
    (h : ∀ m r, m < r → (A r).coeff m = 0) :
    c * lfSum A = lfSum (fun r => c * A r) := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_mul]
  simp_rw [lfSum_coeff]
  have hsum : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (∑ r ∈ Finset.range (p.2+1), (A r).coeff p.2)
        = ∑ r ∈ Finset.range (m+1), (A r).coeff p.2 := by
    intro p hp
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      have hp' : p.1 + p.2 = m := by simpa using hp
      omega
    · intro x hxm hxnot
      simp only [Finset.mem_range] at hxm hxnot
      have hxp : p.2 < x := by omega
      exact h p.2 x hxp
  have hL : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (PowerSeries.coeff p.1) c * ∑ r ∈ Finset.range (p.2+1), (PowerSeries.coeff p.2) (A r))
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (PowerSeries.coeff p.1) c * ∑ r ∈ Finset.range (m+1), (PowerSeries.coeff p.2) (A r) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hsum p hp]
  rw [hL]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [PowerSeries.coeff_mul]

/-- Local finiteness of the positive part. -/
theorem gordonJTermPos_coeff_zero (k j r m : ℕ) (hk : 1 ≤ k) (h : m < r) :
    (gordonJTermPos k j r).coeff m = 0 := by
  unfold gordonJTermPos
  rw [PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by
    have : r ≤ k*r := Nat.le_mul_of_pos_left r (by omega)
    omega)]

/-- Local finiteness of the negative part. -/
theorem gordonJTermNeg_coeff_zero (k j r m : ℕ) (hk : 1 ≤ k) (h : m < r) :
    (gordonJTermNeg k j r).coeff m = 0 := by
  unfold gordonJTermNeg gordonJTermPos
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by
    have : r ≤ k*r := Nat.le_mul_of_pos_left r (by omega)
    omega)]

/-- Lemma 29: `J_{k,i} - J_{k,i-1} = (xq)^{i-1} σ(J_{k,k-i+1})`. -/
theorem gordonJ_recurrence (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonJ k i - gordonJ k (i-1) = (xqPow 0)^(i-1) * xqSubst (gordonJ k (k-i+1)) := by
  have hk : 1 ≤ k := by omega
  have hUfin : ∀ m r, m < r → (gordonUTerm k i r).coeff m = 0 := by
    intro m r hm
    unfold gordonUTerm
    rw [PowerSeries.coeff_X_pow_mul']
    rw [if_neg (by
      have : r ≤ k*r := Nat.le_mul_of_pos_left r hk
      omega)]
  have hPfin : ∀ m r, m < r → (xqSubst (gordonJTermPos k (k-i+1) r)).coeff m = 0 := by
    intro m r hm
    rw [xqSubst_coeff]
    exact mul_eq_zero.mpr (Or.inr (gordonJTermPos_coeff_zero k (k-i+1) r m hk hm))
  have hNfin : ∀ m r, m < r → (xqSubst (gordonJTermNeg k (k-i+1) r)).coeff m = 0 := by
    intro m r hm
    rw [xqSubst_coeff]
    exact mul_eq_zero.mpr (Or.inr (gordonJTermNeg_coeff_zero k (k-i+1) r m hk hm))
  have hL : gordonJ k i - gordonJ k (i-1)
      = lfSum (fun r => gordonUTerm k i r) + lfSum (fun r => gordonVTerm k i r) := by
    unfold gordonJ
    rw [← lfSum_sub]
    rw [show (fun r => gordonJTerm k i r - gordonJTerm k (i-1) r)
        = (fun r => gordonUTerm k i r + gordonVTerm k i r) from by
          funext r
          exact gordonJTerm_difference_factor k i r hi hik]
    rw [lfSum_add]
  have hUre : lfSum (fun r => gordonUTerm k i (r+1)) = lfSum (fun r => gordonUTerm k i r) := by
    rw [lfSum_succ_reindex (gordonUTerm k i) hUfin, gordonUTerm_zero, sub_zero]
  have hVre : lfSum (fun r => gordonVTerm k i r)
      = (xqPow 0)^(i-1) * lfSum (fun r => xqSubst (gordonJTermPos k (k-i+1) r)) := by
    rw [show (fun r => gordonVTerm k i r)
        = (fun r => (xqPow 0)^(i-1) * xqSubst (gordonJTermPos k (k-i+1) r)) from by
          funext r
          exact gordonJTerm_positive_match k i r hi hik]
    rw [lfSum_mul_left _ _ hPfin]
  have hUne : lfSum (fun r => gordonUTerm k i (r+1))
      = -((xqPow 0)^(i-1) * lfSum (fun r => xqSubst (gordonJTermNeg k (k-i+1) r))) := by
    rw [show (fun r => gordonUTerm k i (r+1))
        = (fun r => -((xqPow 0)^(i-1) * xqSubst (gordonJTermNeg k (k-i+1) r))) from by
          funext r
          exact gordonJTerm_negative_reindex k i r hi hik]
    rw [lfSum_neg]
    congr 1
    rw [lfSum_mul_left _ _ hNfin]
  have hR : (xqPow 0)^(i-1) * xqSubst (gordonJ k (k-i+1))
      = (xqPow 0)^(i-1) * lfSum (fun r => xqSubst (gordonJTermPos k (k-i+1) r))
        - (xqPow 0)^(i-1) * lfSum (fun r => xqSubst (gordonJTermNeg k (k-i+1) r)) := by
    unfold gordonJ
    rw [xqSubst_lfSum]
    rw [show (fun r => xqSubst (gordonJTerm k (k-i+1) r))
        = (fun r => xqSubst (gordonJTermPos k (k-i+1) r)
            - xqSubst (gordonJTermNeg k (k-i+1) r)) from by
          funext r
          rw [gordonJTerm_eq_pos_sub_neg, xqSubst_sub]]
    rw [lfSum_sub, mul_sub]
  rw [hL, ← hUre, hVre, hUne, hR]
  ring

/-! ## Lemma 30: the `J` coefficients form a solution of the recurrence -/

/-- The integer extension of `bicoeff`. -/
def bicoeffZ (F : PowerSeries (PowerSeries ℤ)) (m n : ℤ) : ℤ :=
  if hm : m < 0 then 0 else if hn : n < 0 then 0 else
    bicoeff F m.toNat n.toNat

theorem bicoeffZ_of_nonneg (F : PowerSeries (PowerSeries ℤ)) (m n : ℤ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) :
    bicoeffZ F m n = bicoeff F m.toNat n.toNat := by
  unfold bicoeffZ
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem bicoeffZ_of_neg (F : PowerSeries (PowerSeries ℤ)) (m n : ℤ)
    (h : m < 0 ∨ n < 0) : bicoeffZ F m n = 0 := by
  unfold bicoeffZ
  rcases h with h | h
  · rw [dif_pos h]
  · by_cases hm : m < 0
    · rw [dif_pos hm]
    · rw [dif_neg hm, dif_pos h]

/-- The coefficient of `(xq)^a * σ(F)`. -/
theorem bicoeff_xqPow_mul_xqSubst (a m n : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    bicoeff ((xqPow 0)^a * xqSubst F) m n =
      if a ≤ m then (if m ≤ n then bicoeff F (m-a) (n-m) else 0) else 0 := by
  rw [bicoeff]
  rw [show (xqPow 0)^a = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^a *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^a) from by
    rw [xqPow_zero, mul_pow, ← map_pow]]
  rw [mul_assoc]
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases ha : a ≤ m
  · rw [if_pos ha]
    rw [PowerSeries.coeff_C_mul]
    rw [xqSubst_coeff]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hm : m ≤ n
    · rw [if_pos hm]
      simp only [if_pos ha, if_pos hm]
      rfl
    · rw [if_neg hm]
      simp [ha, hm]
  · rw [if_neg ha]
    simp [ha]

/-- The integer version of the coefficient of `(xq)^a * σ(F)`. -/
theorem bicoeffZ_xqPow_mul_xqSubst (a : ℕ) (m n : ℤ) (F : PowerSeries (PowerSeries ℤ)) :
    bicoeffZ ((xqPow 0)^a * xqSubst F) m n = bicoeffZ F (m - a) (n - m) := by
  by_cases hm : m < 0
  · rw [bicoeffZ_of_neg _ _ _ (Or.inl hm)]
    have : m - a < 0 := by omega
    rw [bicoeffZ_of_neg _ _ _ (Or.inl this)]
  · by_cases hn : n < 0
    · rw [bicoeffZ_of_neg _ _ _ (Or.inr hn)]
      have : n - m < 0 := by omega
      rw [bicoeffZ_of_neg _ _ _ (Or.inr this)]
    · have hm' : 0 ≤ m := by omega
      have hn' : 0 ≤ n := by omega
      have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm'
      have hn_nat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn'
      rw [bicoeffZ_of_nonneg _ _ _ hm' hn']
      rw [bicoeff_xqPow_mul_xqSubst]
      by_cases hma : m - a < 0
      · rw [bicoeffZ_of_neg _ _ _ (Or.inl hma)]
        have ha : ¬ a ≤ m.toNat := by omega
        rw [if_neg ha]
      · by_cases hnm : n - m < 0
        · rw [bicoeffZ_of_neg _ _ _ (Or.inr hnm)]
          have ha : a ≤ m.toNat := by omega
          have hmn : ¬ m.toNat ≤ n.toNat := by omega
          rw [if_pos ha, if_neg hmn]
        · rw [bicoeffZ_of_nonneg _ _ _ (by omega) (by omega)]
          have ha : a ≤ m.toNat := by omega
          have hmn : m.toNat ≤ n.toNat := by omega
          rw [if_pos ha, if_pos hmn]
          have e1 : m.toNat - a = (m - a).toNat := by omega
          have e2 : n.toNat - m.toNat = (n - m).toNat := by omega
          rw [e1, e2]

/-- The integer version with the recurrence's indexing. -/
theorem bicoeffZ_xqPow_mul_xqSubst' (i : ℕ) (hi : 1 ≤ i) (m n : ℤ)
    (F : PowerSeries (PowerSeries ℤ)) :
    bicoeffZ ((xqPow 0)^(i-1) * xqSubst F) m n =
      bicoeffZ F (m - (i:ℤ) + 1) (n - m) := by
  rw [bicoeffZ_xqPow_mul_xqSubst]
  congr 2 <;> omega

/-- `X^a * C(X^b) * F` is admissible if `a ≤ b` and `F` is admissible. -/
theorem adm_X_pow_mul_C_X_pow_mul {F : PowerSeries (PowerSeries ℤ)} (hF : Adm F)
    (a b : ℕ) (hab : a ≤ b) :
    Adm ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^a *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^b) * F) := by
  intro m n hn
  rw [bicoeff]
  rw [mul_assoc]
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases ha : a ≤ m
  · rw [if_pos ha]
    rw [PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hb : b ≤ n
    · rw [if_pos hb]
      exact hF (m-a) (n-b) (by omega)
    · rw [if_neg hb]
  · rw [if_neg ha]
    simp

/-- `C g * F` is admissible if `F` is admissible. -/
theorem adm_C_mul {g : PowerSeries ℤ} {F : PowerSeries (PowerSeries ℤ)} (hF : Adm F) :
    Adm (PowerSeries.C g * F) := by
  intro m n hn
  have hcoeff : (PowerSeries.C g * F).coeff m = g * F.coeff m := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, m)]
    · rw [PowerSeries.coeff_C]
      simp
    · intro b hb hne
      rw [PowerSeries.coeff_C]
      have hb' : b.1 + b.2 = m := by simpa using hb
      by_cases hb1 : b.1 = 0
      · have hb2 : b.2 = m := by omega
        exact False.elim (hne (Prod.ext hb1 hb2))
      · rw [if_neg hb1, zero_mul]
    · intro h
      exfalso
      apply h
      simp
  rw [bicoeff, hcoeff, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := by simpa using hp
  change g.coeff p.1 * bicoeff F m p.2 = 0
  rw [hF m p.2 (by omega)]
  simp

/-- Admissibility is closed under subtraction. -/
theorem adm_sub {F G : PowerSeries (PowerSeries ℤ)} (hF : Adm F) (hG : Adm G) :
    Adm (F - G) := by
  rw [sub_eq_add_neg]
  exact adm_add hF (adm_neg hG)

/-- Locally finite sums of admissible series are admissible. -/
theorem adm_lfSum (A : ℕ → PowerSeries (PowerSeries ℤ)) (h : ∀ r, Adm (A r)) :
    Adm (lfSum A) := by
  intro m n hn
  rw [bicoeff, lfSum_coeff, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  change bicoeff (A r) m n = 0
  exact h r m n hn

/-- The positive part of a `J` summand is admissible. -/
theorem adm_gordonJTermPos (k j r : ℕ) (hk : 1 ≤ k) :
    Adm (gordonJTermPos k j r) := by
  have hF : Adm (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r) := by
    have h := adm_C_mul (g := PowerSeries.C ((-1 : ℤ)^r) * D r) (F := T r) (tail_admissible r)
    rwa [map_mul] at h
  have hE : k*r ≤ gordonExponent k j r := by
    unfold gordonExponent
    have hr : r ≤ r^2 := by nlinarith [Nat.zero_le r]
    have hkr : k*r ≤ k*r^2 := Nat.mul_le_mul_left k hr
    nlinarith [hkr, Nat.zero_le ((k+1-j)*r), Nat.zero_le (Nat.choose r 2)]
  rw [show gordonJTermPos k j r
      = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r) *
        PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r) from by
          unfold gordonJTermPos; ring]
  exact adm_X_pow_mul_C_X_pow_mul hF (k*r) (gordonExponent k j r) hE

/-- The negative part of a `J` summand is admissible. -/
theorem adm_gordonJTermNeg (k j r : ℕ) (hk : 1 ≤ k) :
    Adm (gordonJTermNeg k j r) := by
  have hF : Adm (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r) := by
    have h := adm_C_mul (g := PowerSeries.C ((-1 : ℤ)^r) * D r) (F := T r) (tail_admissible r)
    rwa [map_mul] at h
  have hE0 : k*r ≤ gordonExponent k j r := by
    unfold gordonExponent
    have hr : r ≤ r^2 := by nlinarith [Nat.zero_le r]
    have hkr : k*r ≤ k*r^2 := Nat.mul_le_mul_left k hr
    nlinarith [hkr, Nat.zero_le ((k+1-j)*r), Nat.zero_le (Nat.choose r 2)]
  have hj : j ≤ (2*r+1)*j := Nat.le_mul_of_pos_left j (by omega)
  have hE : k*r + j ≤ gordonExponent k j r + (2*r+1)*j := Nat.add_le_add hE0 hj
  rw [show gordonJTermNeg k j r
      = (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r + j) *
        PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k j r + (2*r+1)*j)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r) from by
          unfold gordonJTermNeg gordonJTermPos xqMonomial
          simp only [pow_add, map_mul]
          ring]
  exact adm_X_pow_mul_C_X_pow_mul hF (k*r + j) (gordonExponent k j r + (2*r+1)*j) hE

/-- Every specialized Andrews series is admissible. -/
theorem adm_gordonJ (k i : ℕ) (hk : 1 ≤ k) : Adm (gordonJ k i) := by
  unfold gordonJ
  apply adm_lfSum
  intro r
  rw [gordonJTerm_eq_pos_sub_neg]
  exact adm_sub (adm_gordonJTermPos k i r hk) (adm_gordonJTermNeg k i r hk)

/-- The integer extension of the `J` coefficients. -/
def gordonJcoeff (k i : ℕ) (m n : ℤ) : ℤ := bicoeffZ (gordonJ k i) m n

theorem gordonJcoeff_zero (k : ℕ) (m n : ℤ) : gordonJcoeff k 0 m n = 0 := by
  unfold gordonJcoeff
  rw [gordonJ_zero]
  unfold bicoeffZ
  by_cases hm : m < 0
  · rw [dif_pos hm]
  · by_cases hn : n < 0
    · rw [dif_neg hm, dif_pos hn]
    · rw [dif_neg hm, dif_neg hn]
      simp [bicoeff]

theorem gordonJcoeff_neg (k i : ℕ) (m n : ℤ) (h : m < 0 ∨ n < 0) :
    gordonJcoeff k i m n = 0 := by
  unfold gordonJcoeff
  exact bicoeffZ_of_neg _ _ _ h

theorem gordonJcoeff_zero_n (k i : ℕ) (n : ℤ) (hn : n ≠ 0) :
    gordonJcoeff k i 0 n = 0 := by
  unfold gordonJcoeff
  by_cases hn' : n < 0
  · rw [bicoeffZ_of_neg _ _ _ (Or.inr hn')]
  · have hn'' : 0 ≤ n := by omega
    rw [bicoeffZ_of_nonneg _ _ _ (by omega) hn'']
    rw [bicoeff]
    simp only [Int.toNat_zero]
    by_cases hi : 1 ≤ i
    · rw [gordonJ_coeff_zero k i hi]
      have hnz : n.toNat ≠ 0 := by omega
      simp [hnz]
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [gordonJ_zero]
      simp

theorem gordonJcoeff_m_zero (k i : ℕ) (hk : 1 ≤ k) (m : ℤ) (hm : m ≠ 0) :
    gordonJcoeff k i m 0 = 0 := by
  unfold gordonJcoeff
  by_cases hm' : m < 0
  · rw [bicoeffZ_of_neg _ _ _ (Or.inl hm')]
  · have hm'' : 0 ≤ m := by omega
    rw [bicoeffZ_of_nonneg _ _ _ hm'' (by omega)]
    rw [bicoeff]
    have hmpos : 0 < m.toNat := by omega
    exact adm_gordonJ k i hk m.toNat 0 (by omega)

theorem gordonJcoeff_zero_zero (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonJcoeff k i 0 0 = 1 := by
  unfold gordonJcoeff
  rw [bicoeffZ_of_nonneg _ _ _ (by omega) (by omega)]
  rw [bicoeff]
  simp only [Int.toNat_zero]
  rw [gordonJ_coeff_zero k i hi]
  simp

theorem gordonJcoeff_rec (k i : ℕ) (m n : ℤ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonJcoeff k i m n = gordonJcoeff k (i-1) m n
      + gordonJcoeff k (k-i+1) (m-i+1) (n-m) := by
  have hrec := gordonJ_recurrence k i hi hik
  have hcast : m - ((i-1 : ℕ) : ℤ) = m - i + 1 := by omega
  have hbc : bicoeffZ (gordonJ k i) m n - bicoeffZ (gordonJ k (i-1)) m n
      = bicoeffZ ((xqPow 0)^(i-1) * xqSubst (gordonJ k (k-i+1))) m n := by
    by_cases hneg : m < 0 ∨ n < 0
    · rw [bicoeffZ_of_neg _ _ _ hneg, bicoeffZ_of_neg _ _ _ hneg,
        bicoeffZ_of_neg _ _ _ hneg, sub_zero]
    · push Not at hneg
      rw [bicoeffZ_of_nonneg _ _ _ hneg.1 hneg.2, bicoeffZ_of_nonneg _ _ _ hneg.1 hneg.2,
        bicoeffZ_of_nonneg _ _ _ hneg.1 hneg.2, ← hrec]
      simp only [bicoeff, map_sub]
  unfold gordonJcoeff
  rw [bicoeffZ_xqPow_mul_xqSubst, hcast] at hbc
  linarith

/-- Lemma 30: the `J` coefficients satisfy the hypotheses of `gordonRecurrence_unique`. -/
theorem gordonJcoeff_is_solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ m n, gordonJcoeff k 0 m n = 0) ∧
    (∀ i m n, m < 0 ∨ n < 0 → gordonJcoeff k i m n = 0) ∧
    (∀ i n, n ≠ 0 → gordonJcoeff k i 0 n = 0) ∧
    (∀ i m, m ≠ 0 → gordonJcoeff k i m 0 = 0) ∧
    (∀ i, 1 ≤ i → i ≤ k → gordonJcoeff k i 0 0 = 1) ∧
    (∀ i m n, 1 ≤ i → i ≤ k →
      gordonJcoeff k i m n = gordonJcoeff k (i-1) m n
        + gordonJcoeff k (k-i+1) (m-i+1) (n-m)) := by
  refine ⟨gordonJcoeff_zero k, gordonJcoeff_neg k, ?_, ?_, ?_, ?_⟩
  · intro i n hn
    exact gordonJcoeff_zero_n k i n hn
  · intro i m hm
    exact gordonJcoeff_m_zero k i hk m hm
  · intro i hi hik
    exact gordonJcoeff_zero_zero k i hi hik
  · intro i m n hi hik
    exact gordonJcoeff_rec k i m n hi hik

/-- Lemma 31: `[x^m q^n] J_{k,i} = B_{k,i}(m,n)`. -/
theorem gordonJcoeff_eq_B (k i : ℕ) (m n : ℤ) (hik : i ≤ k) :
    gordonJcoeff k i m n = B k i m n := by
  by_cases hi : 1 ≤ i
  · have hk : 1 ≤ k := by omega
    obtain ⟨hJ0, hJneg, hJ0n, hJm0, hJ00, hJrec⟩ := gordonJcoeff_is_solution k hk
    obtain ⟨hB0, hBneg, hB0n, hBm0, hB00, hBrec⟩ := gordonB_is_solution k
    exact gordonRecurrence_unique k (gordonJcoeff k) (B k)
      hJ0 hB0 hJneg hBneg hJ0n hB0n hJm0 hBm0 hJ00 hB00 hJrec hBrec i m n hik
  · have hi0 : i = 0 := by omega
    subst hi0
    rw [gordonJcoeff_zero]
    exact ((gordonB_is_solution k).1 m n).symm

end
end RamanujanLostNotebook.PartI


