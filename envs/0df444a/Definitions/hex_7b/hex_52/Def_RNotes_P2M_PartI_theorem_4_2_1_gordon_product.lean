-- Prove2me | Definitions.hex_7b.hex_52.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_product
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_product
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:12:36.661197+00:00
-- url     : https://prove2.me/theorems/7b5250d4-d1a5-5220-9b9a-76766e02b273
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_product
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_product` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_product of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_4e.hex_27.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_jseries
import Definitions.hex_d4.hex_a1.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_tail
import Definitions.hex_60.hex_ab.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_freq
import Definitions.hex_60.hex_3a.Def_RNotes_P2M_PartI_corollary_4_2_1_e

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package E: specialization and the product.

`QInv = (q;q)_∞^{-1}`, `M = 2k+1`.  We prove
`ε(J_{k,i}) = r4G ℤ (m ↦ ¬(m mod M = 0 ∨ m mod M = i ∨ m mod M = M-i))`.
-/
namespace RamanujanLostNotebook.PartI
open PowerSeries
open scoped BigOperators

noncomputable section

/-- `r^2 = r + 2 * C(r,2)`. -/
theorem sq_eq_add_two_mul_choose_two (r : ℕ) : r^2 = r + 2 * Nat.choose r 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith [ih]

/-- Lemma 33 (additive form): `E_{k,i}(r) + i*r = M * C(r+1,2)`, with `M = 2k+1`. -/
theorem gordonExponent_theta_form_add (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i r + i*r = (2*k+1) * Nat.choose (r+1) 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 1 + t := ⟨k - (j+1), by omega⟩
  unfold gordonExponent
  have h : Nat.choose (r+1) 2 = r + Nat.choose r 2 := by
    rw [Nat.choose_succ_succ]
    simp [add_comm]
  rw [h]
  have hsub : (j+1+t)+1-(j+1) = t+1 := by omega
  rw [hsub]
  have hsq : r^2 = r + 2 * Nat.choose r 2 := sq_eq_add_two_mul_choose_two r
  nlinarith [hsq]

/-- Lemma 33 (first form): `E_{k,i}(r) = M * C(r+1,2) - i*r`, with `M = 2k+1`. -/
theorem gordonExponent_theta_form (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i r = (2*k+1) * Nat.choose (r+1) 2 - i*r := by
  have h := gordonExponent_theta_form_add k i r hi hik
  omega

/-- Lemma 33 (second form): `E_{k,i}(r) + (2r+1)i = M * C(r+1,2) + i*(r+1)`. -/
theorem gordonExponent_theta_form_add' (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonExponent k i r + (2*r+1)*i = (2*k+1) * Nat.choose (r+1) 2 + i*(r+1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 1 + t := ⟨k - (j+1), by omega⟩
  unfold gordonExponent
  have h : Nat.choose (r+1) 2 = r + Nat.choose r 2 := by
    rw [Nat.choose_succ_succ]
    simp [add_comm]
  rw [h]
  have hsub : (j+1+t)+1-(j+1) = t+1 := by omega
  rw [hsub]
  have hsq : r^2 = r + 2 * Nat.choose r 2 := sq_eq_add_two_mul_choose_two r
  nlinarith [hsq]

/-! ## Evaluation at `x = 1` of monomial multiples -/

/-- Summing `f (m-a)` over `m ≥ a` up to `n` reindexes to `m' < n+1-a`. -/
theorem sum_range_ite_ge (f : ℕ → ℤ) (a n : ℕ) :
    (∑ m ∈ Finset.range (n+1), if a ≤ m then f (m-a) else 0)
      = ∑ m' ∈ Finset.range (n+1-a), f m' := by
  rw [← Finset.sum_filter]
  have h1 : (Finset.range (n+1)).filter (fun m => a ≤ m) = Finset.Ico a (n+1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m' hm'
  rw [Nat.add_sub_cancel_left]

/-- `ε` of a constant series. -/
theorem evalXOne_C (f : PowerSeries ℤ) :
    evalXOne (PowerSeries.C f) = f := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff, Finset.sum_eq_single 0]
  · simp [bicoeff]
  · intro m hm hm0
    simp [bicoeff, PowerSeries.coeff_C, hm0]
  · intro h
    exfalso
    apply h
    simp

/-- `ε(X^a · q^b · F) = q^b · ε(F)` for admissible `F` and `a ≤ b`. -/
theorem evalXOne_X_pow_mul_C_X_pow_mul {F : PowerSeries (PowerSeries ℤ)} (hF : Adm F)
    (a b : ℕ) (hab : a ≤ b) :
    evalXOne ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^a *
      PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^b) * F) =
      (PowerSeries.X : PowerSeries ℤ)^b * evalXOne F := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff, PowerSeries.coeff_X_pow_mul']
  by_cases hn : b ≤ n
  · rw [if_pos hn, evalXOne_coeff]
    have hterm : ∀ m,
        bicoeff ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^a *
          PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^b) * F) m n
        = if a ≤ m then bicoeff F (m-a) (n-b) else 0 := by
      intro m
      rw [bicoeff, mul_assoc, PowerSeries.coeff_X_pow_mul']
      by_cases ham : a ≤ m
      · rw [if_pos ham, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hn]
        simp only [if_pos ham, bicoeff]
      · rw [if_neg ham]
        simp [ham]
    simp_rw [hterm]
    rw [sum_range_ite_ge (fun m => bicoeff F m (n-b)) a n]
    have hsub : (∑ m ∈ Finset.range (n-b+1), bicoeff F m (n-b))
        = ∑ m ∈ Finset.range (n+1-a), bicoeff F m (n-b) := by
      apply Finset.sum_subset
      · intro m hm
        simp only [Finset.mem_range] at hm ⊢
        omega
      · intro m hm hmnot
        simp only [Finset.mem_range] at hm hmnot
        exact hF m (n-b) (by omega)
    rw [hsub]
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m hm
    rw [bicoeff, mul_assoc, PowerSeries.coeff_X_pow_mul']
    by_cases ham : a ≤ m
    · rw [if_pos ham, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg hn]
    · rw [if_neg ham]
      simp

/-- `ε` of a monomial `x^a q^b`. -/
theorem evalXOne_xqMonomial (a b : ℕ) (hab : a ≤ b) :
    evalXOne (xqMonomial a b) = (PowerSeries.X : PowerSeries ℤ)^b := by
  have h := evalXOne_X_pow_mul_C_X_pow_mul (F := (1 : PowerSeries (PowerSeries ℤ)))
    adm_one a b hab
  simpa [xqMonomial, evalXOne_one] using h

/-- The unilateral theta series `∑_r (-1)^r (q^{E_{k,i}(r)} - q^{E_{k,i}(r)+(2r+1)i})`. -/
def gordonUnilateral (k i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n+1),
    ((-1 : ℤ)^r) * ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
      (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff n)

/-- `ε` of the `r`-th summand of `J_{k,i}`. -/
theorem evalXOne_gordonJTerm (k i r : ℕ) (hk : 1 ≤ k) :
    evalXOne (gordonJTerm k i r) =
      RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        (PowerSeries.C ((-1 : ℤ)^r) *
          ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
            (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i))) := by
  have h1 : Adm (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) : PowerSeries (PowerSeries ℤ)) := by
    simpa using adm_C_mul (g := PowerSeries.C ((-1 : ℤ)^r))
      (F := (1 : PowerSeries (PowerSeries ℤ))) adm_one
  have h2 : Adm (PowerSeries.C (D r) : PowerSeries (PowerSeries ℤ)) := by
    simpa using adm_C_mul (g := D r)
      (F := (1 : PowerSeries (PowerSeries ℤ))) adm_one
  have h3 : Adm (T r) := tail_admissible r
  have hb : i ≤ (2*r+1)*i := by nlinarith [Nat.zero_le r, Nat.zero_le i]
  have h4 : Adm (1 - xqMonomial i ((2*r+1)*i)) := by
    apply adm_sub adm_one
    simpa [xqMonomial] using adm_X_pow_mul_C_X_pow_mul
      (F := (1 : PowerSeries (PowerSeries ℤ))) adm_one i ((2*r+1)*i) hb
  have hGadm : Adm (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r *
      (1 - xqMonomial i ((2*r+1)*i))) :=
    adm_mul (adm_mul (adm_mul h1 h2) h3) h4
  have hsplit : gordonJTerm k i r =
      (PowerSeries.X : PowerSeries (PowerSeries ℤ))^(k*r) *
        PowerSeries.C ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r)) *
        (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r *
          (1 - xqMonomial i ((2*r+1)*i))) := by
    unfold gordonJTerm
    ring
  have hEbound : k*r ≤ gordonExponent k i r := by
    have hr2 : r ≤ r^2 := by rw [sq]; exact Nat.le_mul_self r
    unfold gordonExponent
    exact le_trans (Nat.mul_le_mul_left k hr2)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hG : evalXOne (PowerSeries.C (PowerSeries.C ((-1 : ℤ)^r)) * PowerSeries.C (D r) * T r *
      (1 - xqMonomial i ((2*r+1)*i))) =
      PowerSeries.C ((-1 : ℤ)^r) * D r * S r *
        (1 - (PowerSeries.X : PowerSeries ℤ)^((2*r+1)*i)) := by
    rw [evalXOne_mul (adm_mul (adm_mul h1 h2) h3) h4,
      evalXOne_mul (adm_mul h1 h2) h3, evalXOne_mul h1 h2]
    rw [evalXOne_C, evalXOne_C]
    rw [show evalXOne (T r) = S r from rfl]
    have hxq : evalXOne (1 - xqMonomial i ((2*r+1)*i)) =
        1 - (PowerSeries.X : PowerSeries ℤ)^((2*r+1)*i) := by
      rw [sub_eq_add_neg, evalXOne_add, evalXOne_one, evalXOne_neg,
        evalXOne_xqMonomial i ((2*r+1)*i) hb, ← sub_eq_add_neg]
    rw [hxq]
  rw [hsplit, evalXOne_X_pow_mul_C_X_pow_mul hGadm (k*r) (gordonExponent k i r) hEbound, hG]
  have hDS : D r * S r = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ :=
    qFactorialInv_mul_tailAtOne r
  calc
    (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) *
        (PowerSeries.C ((-1 : ℤ)^r) * D r * S r *
          (1 - (PowerSeries.X : PowerSeries ℤ)^((2*r+1)*i)))
        = (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) *
            (PowerSeries.C ((-1 : ℤ)^r) * (D r * S r) *
              (1 - (PowerSeries.X : PowerSeries ℤ)^((2*r+1)*i))) := by ring
    _ = (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) *
            (PowerSeries.C ((-1 : ℤ)^r) * RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
              (1 - (PowerSeries.X : PowerSeries ℤ)^((2*r+1)*i))) := by rw [hDS]
    _ = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        (PowerSeries.C ((-1 : ℤ)^r) *
          ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
            (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i))) := by
      rw [pow_add]
      ring

/-- Coefficient formula for `ε` of the locally finite sum `J_{k,i}`. -/
theorem evalXOne_gordonJ_coeff (k i n : ℕ) (hk : 1 ≤ k) :
    (evalXOne (gordonJ k i)).coeff n =
      ∑ r ∈ Finset.range (n+1), (evalXOne (gordonJTerm k i r)).coeff n := by
  unfold gordonJ
  rw [evalXOne_coeff]
  simp only [bicoeff, lfSum_coeff, map_sum]
  have hL : (∑ m ∈ Finset.range (n+1), ∑ r ∈ Finset.range (m+1),
      (PowerSeries.coeff n) ((PowerSeries.coeff m) (gordonJTerm k i r)))
      = ∑ m ∈ Finset.range (n+1), ∑ r ∈ Finset.range (n+1),
      (PowerSeries.coeff n) ((PowerSeries.coeff m) (gordonJTerm k i r)) := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_range] at hr hm ⊢
      omega
    · intro r hr hrm
      simp only [Finset.mem_range] at hr hrm
      rw [gordonJTerm_coeff_zero k i r m hk (by omega)]
      simp
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [evalXOne_coeff]
  rfl

/-- Lemma 32: `ε(J_{k,i}) = (q;q)_∞^{-1} · ∑_r (-1)^r (q^{E(r)} - q^{E(r)+(2r+1)i})`. -/
theorem evalXOne_gordonJ_eq (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    evalXOne (gordonJ k i) =
      RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * gordonUnilateral k i := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_gordonJ_coeff k i n hk]
  have hterm : ∀ r, (evalXOne (gordonJTerm k i r)).coeff n =
      (-1 : ℤ)^r * (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
          (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i))).coeff n := by
    intro r
    rw [evalXOne_gordonJTerm k i r hk, mul_left_comm, PowerSeries.coeff_C_mul]
  have hextend : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∑ r ∈ Finset.range (p.2+1),
        (-1 : ℤ)^r * ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
          (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff p.2)
      = ∑ r ∈ Finset.range (n+1),
        (-1 : ℤ)^r * ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
          (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff p.2 := by
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_range] at hr ⊢
      omega
    · intro r hr hrnot
      simp only [Finset.mem_range] at hr hrnot
      have hE : p.2 < gordonExponent k i r := by
        have hr2 : r ≤ r^2 := by rw [sq]; exact Nat.le_mul_self r
        have hkr : r^2 ≤ k*r^2 := Nat.le_mul_of_pos_left (r^2) (by omega)
        have h1 : r ≤ gordonExponent k i r := by
          unfold gordonExponent
          exact le_trans hr2 (le_trans hkr
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        omega
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        if_neg (by omega), if_neg (by omega)]
      simp
  have hLHS : (∑ r ∈ Finset.range (n+1), (evalXOne (gordonJTerm k i r)).coeff n)
      = ∑ r ∈ Finset.range (n+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
           (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ).coeff p.1 *
            ((-1 : ℤ)^r *
              ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
                (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff p.2) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hterm r, PowerSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring_nf
  have hRHS : (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ * gordonUnilateral k i).coeff n
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
           (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ).coeff p.1 *
            ∑ r ∈ Finset.range (n+1),
              (-1 : ℤ)^r *
                ((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
                  (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff p.2 := by
    rw [PowerSeries.coeff_mul]
    simp only [gordonUnilateral, PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hextend p hp]
  rw [hLHS, hRHS, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-! ## Lemma 34: the unilateral series is the bilateral theta series -/

/-- `2 * r4E i (M-i) 0 z` in integer form. -/
theorem r4E_zero_two_int (i M : ℕ) (hiM : i ≤ M) (z : ℤ) :
    2 * (r4E i (M-i) 0 z : ℤ) = (M:ℤ)*z*z + (2*(i:ℤ) - M)*z := by
  have h := r4E2 i (M-i) 0 z
  rw [Nat.cast_sub hiM] at h
  push_cast at h
  linear_combination h

theorem choose_two_succ_mul_two (r : ℕ) : Nat.choose (r+1) 2 * 2 = (r+1) * r := by
  have h : Nat.choose (r+1) 2 = r + Nat.choose r 2 := by
    rw [Nat.choose_succ_succ]; simp [add_comm]
  have hsq := sq_eq_add_two_mul_choose_two r
  rw [h]; nlinarith [hsq]

/-- `r4E i (M-i) 0` at `r+1`, in binomial form. -/
theorem r4E_zero_succ_choose (i M r : ℕ) (hiM : i ≤ M) :
    r4E i (M-i) 0 ((r+1 : ℕ) : ℤ) = M * Nat.choose (r+1) 2 + i * (r+1) := by
  have h := r4E_zero_two_int i M hiM ((r+1 : ℕ) : ℤ)
  have hc : ((Nat.choose (r+1) 2 : ℕ) : ℤ) * 2 = ((r:ℤ)+1) * r := by
    exact_mod_cast choose_two_succ_mul_two r
  generalize r4E i (M-i) 0 ((r+1 : ℕ) : ℤ) = E at h ⊢
  push_cast at h
  have key : (2:ℤ) * E = 2 * ((M:ℤ) * (Nat.choose (r+1) 2 : ℕ) + i * ((r:ℤ)+1)) := by
    linear_combination h - (M:ℤ) * hc
  have key2 := mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) key
  exact_mod_cast key2

/-- `r4E i (M-i) 0` at `-(r+1)`, in binomial form. -/
theorem r4E_zero_neg_choose (i M r : ℕ) (hiM : i ≤ M) :
    r4E i (M-i) 0 (-(r+1 : ℤ)) = M * Nat.choose (r+2) 2 - i * (r+1) := by
  have h := r4E_zero_two_int i M hiM (-(r+1 : ℤ))
  have hc : ((Nat.choose (r+2) 2 : ℕ) : ℤ) * 2 = ((r:ℤ)+2) * ((r:ℤ)+1) := by
    have := choose_two_succ_mul_two (r+1)
    exact_mod_cast this
  generalize r4E i (M-i) 0 (-(r+1 : ℤ)) = E at h ⊢
  have key : (2:ℤ) * ((E:ℤ) + i*((r:ℤ)+1)) = 2 * ((M:ℤ) * (Nat.choose (r+2) 2 : ℕ)) := by
    linear_combination h - (M:ℤ) * hc
  have key2 := mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) key
  have hN : E + i*(r+1) = M * Nat.choose (r+2) 2 := by exact_mod_cast key2
  rw [← hN, Nat.add_sub_cancel]

/-- The exponent of the bilateral theta series, in the two ranges. -/
theorem r4E_zero_succ_eq (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    r4E i (2*k+1-i) 0 ((r+1 : ℕ) : ℤ) = gordonExponent k i r + (2*r+1)*i := by
  rw [r4E_zero_succ_choose i (2*k+1) r (by omega), gordonExponent_theta_form_add' k i r hi hik]

theorem r4E_zero_neg_eq (k i r : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    r4E i (2*k+1-i) 0 (-(r+1 : ℤ)) = gordonExponent k i (r+1) := by
  rw [r4E_zero_neg_choose i (2*k+1) r (by omega), gordonExponent_theta_form k i (r+1) hi hik]

/-- The exponents tend to infinity. -/
theorem gordonExponent_ge (k i r : ℕ) (hk : 1 ≤ k) : r ≤ gordonExponent k i r := by
  have hr2 : r ≤ r^2 := by rw [sq]; exact Nat.le_mul_self r
  have hkr : r^2 ≤ k*r^2 := Nat.le_mul_of_pos_left (r^2) (by omega)
  unfold gordonExponent
  exact le_trans hr2 (le_trans hkr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

/-- The bilateral exponent dominates `|z|`. -/
theorem r4E_zero_ge_abs (i M z : ℕ) (hi : 1 ≤ i) (hiM : i ≤ M) :
    (z : ℤ) ≤ (r4E i (M-i) 0 (z : ℤ) : ℤ) := by
  have h := r4E_zero_two_int i M hiM (z : ℤ)
  have hz : (0:ℤ) ≤ z := Nat.cast_nonneg z
  have hi' : (1:ℤ) ≤ i := by exact_mod_cast hi
  have hzz : (0:ℤ) ≤ (M:ℤ) * ((z:ℤ) * ((z:ℤ) - 1)) := by
    apply mul_nonneg (Nat.cast_nonneg M)
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · simp [h0]
    · have : (1:ℤ) ≤ z := by exact_mod_cast h0
      nlinarith
  have hiz : (z:ℤ) ≤ i * z := le_mul_of_one_le_left hz hi'
  nlinarith [h, hzz, hiz]

theorem r4E_zero_neg_ge_abs (i M r : ℕ) (hi : 1 ≤ i) (hiM : i < M) :
    ((r+1 : ℕ) : ℤ) ≤ (r4E i (M-i) 0 (-(r+1 : ℤ)) : ℤ) := by
  have h := r4E_zero_two_int i M hiM.le (-(r+1 : ℤ))
  have hr : (0:ℤ) ≤ r := Nat.cast_nonneg r
  have hM : (i:ℤ) + 1 ≤ M := by exact_mod_cast hiM
  have hMr : (0:ℤ) ≤ (M:ℤ) * r := mul_nonneg (Nat.cast_nonneg M) hr
  have key : (0:ℤ) ≤ ((r:ℤ)+1) * ((M:ℤ)*r + 2*((M:ℤ) - i - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  push_cast
  nlinarith [h, key]

/-- Support bound for the bilateral theta series. -/
theorem r4E_zero_support (i M n : ℕ) (hi : 1 ≤ i) (hiM : i < M) :
    ∀ z : ℤ, r4E i (M-i) 0 z = n → -(n:ℤ) ≤ z ∧ z ≤ n := by
  intro z hz
  constructor
  · by_contra h
    push Not at h
    have hzneg : z < 0 := by omega
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = -(r+1 : ℤ) := by
      refine ⟨(-z - 1).toNat, ?_⟩
      omega
    have hge := r4E_zero_neg_ge_abs i M r hi hiM
    omega
  · by_contra h
    push Not at h
    have hzpos : 0 ≤ z := by omega
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = (r : ℤ) := by
      exact ⟨z.toNat, by omega⟩
    have hge := r4E_zero_ge_abs i M r hi hiM.le
    omega

/-- The bilateral theta series. -/
def gordonTheta (M i : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => ∑' z : ℤ, if r4E i (M-i) 0 z = n then (-1:ℂ)^z else 0)

theorem gordonTheta_eq_r4T (M i : ℕ) : gordonTheta M i = r4T i (M-i) 0 := rfl

/-- Lemma 34: the unilateral series is the bilateral theta series. -/
theorem gordonUnilateral_eq_gordonTheta (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    PowerSeries.map (Int.castRingHom ℂ) (gordonUnilateral k i) = gordonTheta (2*k+1) i := by
  have hM : i < 2*k+1 := by omega
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, eq_intCast, gordonTheta, PowerSeries.coeff_mk]
  have hLHS : ((gordonUnilateral k i).coeff n : ℂ) =
      (if n = 0 then 1 else 0)
      - ∑ r ∈ Finset.range n, (-1:ℂ)^r * (if gordonExponent k i (r+1) = n then 1 else 0)
      - ∑ r ∈ Finset.range n, (-1:ℂ)^r * (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0) := by
    unfold gordonUnilateral
    rw [PowerSeries.coeff_mk]
    push_cast
    have hsplit : ∀ r ∈ Finset.range (n+1),
        (-1:ℂ)^r * ((((PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r) -
          (PowerSeries.X : PowerSeries ℤ)^(gordonExponent k i r + (2*r+1)*i)).coeff n : ℤ) : ℂ)
        = (-1:ℂ)^r * (if gordonExponent k i r = n then 1 else 0)
          - (-1:ℂ)^r * (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0) := by
      intro r _
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      generalize gordonExponent k i r + (2*r+1)*i = b
      generalize gordonExponent k i r = a
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring) | simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hfirst : (∑ r ∈ Finset.range (n+1), (-1:ℂ)^r *
        (if gordonExponent k i r = n then 1 else 0))
        = (if n = 0 then 1 else 0)
          - ∑ r ∈ Finset.range n, (-1:ℂ)^r * (if gordonExponent k i (r+1) = n then 1 else 0) := by
      rw [Finset.sum_range_succ']
      have h0 : gordonExponent k i 0 = 0 := by simp [gordonExponent, Nat.choose_eq_zero_of_lt]
      have hz : (if (0:ℕ) = n then (1:ℂ) else 0) = if n = 0 then 1 else 0 := by
        by_cases hn : n = 0
        · subst hn; rfl
        · rw [if_neg (Ne.symm hn), if_neg hn]
      rw [h0, pow_zero, one_mul, hz]
      have hs : ∀ r ∈ Finset.range n,
          (-1:ℂ)^(r+1) * (if gordonExponent k i (r+1) = n then 1 else 0)
          = -((-1:ℂ)^r * (if gordonExponent k i (r+1) = n then 1 else 0)) := by
        intro r _; rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hs, Finset.sum_neg_distrib]
      ring
    have hsecond : (∑ r ∈ Finset.range (n+1), (-1:ℂ)^r *
        (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0))
        = ∑ r ∈ Finset.range n, (-1:ℂ)^r *
          (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0) := by
      rw [Finset.sum_range_succ]
      have hvan : gordonExponent k i n + (2*n+1)*i ≠ n := by
        have hge : n ≤ gordonExponent k i n := gordonExponent_ge k i n hk
        have hpos : 0 < (2*n+1)*i := Nat.mul_pos (by omega) (by omega)
        omega
      simp [hvan]
    rw [hfirst, hsecond]
  have hRHS : (∑' z : ℤ, if r4E i (2*k+1-i) 0 z = n then (-1:ℂ)^z else 0) =
      (if n = 0 then 1 else 0)
      - ∑ r ∈ Finset.range n, (-1:ℂ)^r * (if gordonExponent k i (r+1) = n then 1 else 0)
      - ∑ r ∈ Finset.range n, (-1:ℂ)^r * (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0) := by
    obtain ⟨F, hF⟩ : ∃ F : ℤ → ℂ,
        F = fun z => if r4E i (2*k+1-i) 0 z = n then (-1:ℂ)^z else 0 := ⟨_, rfl⟩
    have hg : (∑' z : ℤ, if r4E i (2*k+1-i) 0 z = n then (-1:ℂ)^z else 0) = ∑' z, F z := by
      subst hF; rfl
    rw [hg]
    have hpos : ∀ r : ℕ, F ((r+1 : ℕ) : ℤ) =
        -((-1:ℂ)^r * (if gordonExponent k i r + (2*r+1)*i = n then 1 else 0)) := by
      intro r
      simp only [hF]
      rw [r4E_zero_succ_eq k i r hi hik, zpow_natCast, pow_succ]
      split_ifs <;> ring
    have hneg : ∀ r : ℕ, F (-((r:ℤ)+1)) =
        -((-1:ℂ)^r * (if gordonExponent k i (r+1) = n then 1 else 0)) := by
      intro r
      simp only [hF]
      have hs : (-1:ℂ)^(-((r:ℤ)+1)) = -(-1:ℂ)^r := by
        rw [← inv_zpow', inv_neg_one, show ((r:ℤ)+1) = ((r+1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_succ]
        ring
      rw [r4E_zero_neg_eq k i r hi hik, hs]
      split_ifs <;> ring
    have h0' : F ((0:ℕ):ℤ) = if n = 0 then 1 else 0 := by
      rw [hF, Nat.cast_zero]
      show (if r4E i (2*k+1-i) 0 0 = n then (-1:ℂ)^(0:ℤ) else 0) = _
      have hE0 : r4E i (2*k+1-i) 0 0 = 0 := by
        simp [r4E, RNotes.thetaForwardExponent, RNotes.thetaBackwardExponent]
      rw [hE0, zpow_zero]
      by_cases hn : n = 0
      · subst hn; rfl
      · rw [if_neg (Ne.symm hn), if_neg hn]
    have hA : HasSum (fun r : ℕ => F r) (∑ r ∈ Finset.range (n+1), F r) := by
      apply hasSum_sum_of_ne_finset_zero
      intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      simp only [hF]
      refine if_neg (fun hE => ?_)
      have := (r4E_zero_support i (2*k+1) n hi hM (r:ℤ) hE).2
      omega
    have hB : HasSum (fun r : ℕ => F (-((r:ℤ)+1))) (∑ r ∈ Finset.range n, F (-((r:ℤ)+1))) := by
      apply hasSum_sum_of_ne_finset_zero
      intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      simp only [hF]
      refine if_neg (fun hE => ?_)
      have := (r4E_zero_support i (2*k+1) n hi hM _ hE).1
      omega
    rw [(hA.of_nat_of_neg_add_one hB).tsum_eq, Finset.sum_range_succ',
      Finset.sum_congr rfl (fun r _ => hpos r), Finset.sum_congr rfl (fun r _ => hneg r), h0',
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  rw [hLHS, hRHS]

/-! ## Lemma 35: the theta series is the Jacobi triple product -/

/-- Lemma 35: `Θ_{M,i} = (q^i;q^M)_∞ (q^{M-i};q^M)_∞ (q^M;q^M)_∞`. -/
theorem gordonTheta_eq_r4P (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    gordonTheta (2*k+1) i = r4P ℂ (r4Triple i (2*k+1-i) (2*k+1)) := by
  rw [gordonTheta_eq_r4T]
  apply r4T_triple
  · omega
  · omega
  · omega
  · omega

/-! ## Lemma 36: the residue arithmetic -/

/-- Lemma 36: the three residue classes are exactly the `r4AP` progressions. -/
theorem gordonResidues_arithmetic (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    (∀ m : ℕ, 0 < m → (r4AP i (2*k+1) m ↔ m % (2*k+1) = i)) ∧
    (∀ m : ℕ, 0 < m → (r4AP (2*k+1-i) (2*k+1) m ↔ m % (2*k+1) = 2*k+1-i)) ∧
    (∀ m : ℕ, 0 < m → (r4AP (2*k+1) (2*k+1) m ↔ m % (2*k+1) = 0)) := by
  have hM : 0 < 2*k+1 := by omega
  have hiM : i < 2*k+1 := by omega
  have hMi : 0 < 2*k+1-i := by omega
  have hMiM : 2*k+1-i < 2*k+1 := by omega
  constructor
  · intro m hm
    rw [r4AP_mod i (2*k+1) m hi hiM.le hm, Nat.mod_eq_of_lt hiM]
  constructor
  · intro m hm
    rw [r4AP_mod (2*k+1-i) (2*k+1) m hMi hMiM.le hm, Nat.mod_eq_of_lt hMiM]
  · intro m hm
    rw [r4AP_mod (2*k+1) (2*k+1) m hM le_rfl hm, Nat.mod_self]

/-! ## Lemma 37: the forbidden factors cancel -/

/-- `(q;q)_∞` as the locally finite product `∏ (1 - X^(i+1))`. -/
theorem r4P_all_eq_qPochInfPS :
    r4P ℤ (fun _ => True) = RNotesQseries.PartIV.Ch19.qPochInfPS ℤ := by
  apply PowerSeries.ext
  intro n
  unfold r4P
  rw [r4Prod_coeff _ (r4Neg_stable ℤ (fun _ => True)) n n le_rfl]
  simp only [r4Neg, if_true]
  rw [RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    ℤ n (n+1) (by omega)]
  rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp

/-- `(q;q)_∞^{-1}` is the partition generating function. -/
theorem r4G_all_eq_partition :
    r4G ℤ (fun _ => True) = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ := by
  have hG : RNotesQseries.PartIV.Ch19.qPochInfPS ℤ * r4G ℤ (fun _ => True) = 1 := by
    rw [← r4P_all_eq_qPochInfPS]
    exact r4PG ℤ (fun _ => True)
  have hP := RNotesQseries.PartIV.Ch19.partitionGenFun_mul_qPochInfPS ℤ
  have hmul : RNotesQseries.PartIV.Ch19.qPochInfPS ℤ * r4G ℤ (fun _ => True) =
      RNotesQseries.PartIV.Ch19.qPochInfPS ℤ *
        RNotesQseries.PartIV.Ch19.partitionGenFun ℤ := by
    calc
      _ = 1 := hG
      _ = RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
          RNotesQseries.PartIV.Ch19.qPochInfPS ℤ := hP.symm
      _ = _ := mul_comm _ _
  exact (RNotesQseries.PartIV.Ch19.isUnit_qPochInfPS ℤ).mul_right_inj.mp hmul

/-- Lemma 37: the three forbidden factors cancel against `(q;q)_∞^{-1}`. -/
theorem forbiddenFactors_cancel (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        r4P ℤ (r4Triple i (2*k+1-i) (2*k+1))
      = r4G ℤ (fun m => ¬(m % (2*k+1) = 0 ∨ m % (2*k+1) = i ∨
          m % (2*k+1) = 2*k+1-i)) := by
  have hcongr : r4G ℤ (fun m => ¬ r4Triple i (2*k+1-i) (2*k+1) m)
      = r4G ℤ (fun m => ¬(m % (2*k+1) = 0 ∨ m % (2*k+1) = i ∨
          m % (2*k+1) = 2*k+1-i)) := by
    apply r4G_congr
    intro m hm
    have h := gordonResidues_arithmetic k i hk hi hik
    unfold r4Triple
    rw [h.1 m hm, h.2.1 m hm, h.2.2 m hm]
    tauto
  rw [← r4G_all_eq_partition, mul_comm,
    r4P_G_complement ℤ (r4Triple i (2*k+1-i) (2*k+1)), hcongr]

theorem forbiddenFactors_cancel_coeff (k i N : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ *
        r4P ℤ (r4Triple i (2*k+1-i) (2*k+1))).coeff N
      = (r4G ℤ (fun m => ¬(m % (2*k+1) = 0 ∨ m % (2*k+1) = i ∨
          m % (2*k+1) = 2*k+1-i))).coeff N :=
  congrArg (fun p : PowerSeries ℤ => p.coeff N) (forbiddenFactors_cancel k i hk hi hik)

/-! ## Lemma 38: `ε(J_{k,i})` is the forbidden-residue generating function -/

/-- Lemma 38: `ε(J_{k,i}) = r4G ℤ (m ↦ ¬(m mod (2k+1) = 0 ∨ m mod (2k+1) = i ∨ m mod (2k+1) = 2k+1-i))`. -/
theorem evalXOne_gordonJ_eq_r4G (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) (hik : i ≤ k) :
    evalXOne (gordonJ k i) =
      r4G ℤ (fun m => ¬(m % (2*k+1) = 0 ∨ m % (2*k+1) = i ∨
        m % (2*k+1) = 2*k+1-i)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective)
  rw [evalXOne_gordonJ_eq k i hk hi hik, map_mul,
    RNotesQseries.PartIV.Ch19.map_partitionGenFun,
    gordonUnilateral_eq_gordonTheta k i hk hi hik, gordonTheta_eq_r4P k i hk hi hik,
    ← r4P_map (Int.castRingHom ℂ),
    ← RNotesQseries.PartIV.Ch19.map_partitionGenFun (Int.castRingHom ℂ),
    ← map_mul, ← forbiddenFactors_cancel k i hk hi hik]

end
end RamanujanLostNotebook.PartI


