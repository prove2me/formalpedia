-- Prove2me | solution 2 for OddPermSum.Evaluation.equal_row_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:51.204853+00:00
-- url     : https://prove2.me/submissions/0dd9cf97-248e-4686-9458-ec9fbefbc85b

import Definitions.hex_ce.hex_a9.Def_OddPermSum_Evaluation_phi
import Definitions.hex_a7.hex_c4.Def_OddPermSum_Evaluation_gradient
import Definitions.hex_77.hex_e3.Def_OddPermSum_Evaluation_gradientCoefficient

set_option autoImplicit false
open Finset
namespace OPS.MB
open OddPermSum.Evaluation Equiv

variable {R : Type*} [CommRing R]

theorem phi_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Perm (Fin n), if Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]
  refine sum_congr rfl fun π _ => ?_
  split_ifs <;> simp

theorem ind_mul [CharP R 2] (a b : ℤˣ) :
    (if a * b = -1 then (1:R) else 0) = (if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

theorem ind_prod [CharP R 2] {ι : Type*} (s : Finset ι) (g : ι → ℤˣ) :
    (if ∏ x ∈ s, g x = -1 then (1:R) else 0) = ∑ x ∈ s, (if g x = -1 then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ind_mul, ih]

theorem odd_ind [CharP R 2] {n : ℕ} (π : Perm (Fin n)) :
    (if Perm.sign π = -1 then (1:R) else 0) = ∑ i, ∑ j, if i < j ∧ π j < π i then 1 else 0 := by
  rw [Perm.sign_eq_prod_prod_Ioi, ind_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [ind_prod]
  rw [show (∑ j, if i < j ∧ π j < π i then (1:R) else 0) = ∑ j ∈ Ioi i, if π j < π i then 1 else 0
    from by rw [← sum_filter, ← sum_filter]; congr 1; ext j; simp]
  refine sum_congr rfl fun j hj => ?_
  have hij : i < j := by simpa using hj
  have hne : π i ≠ π j := fun h => (ne_of_lt hij) (π.injective h)
  by_cases h : π i < π j
  · have : ¬ π j < π i := not_lt.2 h.le
    simp [h, this]
  · have : π j < π i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
    simp [h, this]

theorem det_char2 [CharP R 2] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ π : Perm (Fin n), ∏ h, M h (π h) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine sum_congr rfl fun π _ => ?_
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> rw [h]
  · simp [Matrix.transpose_apply]
  · rw [Units.neg_smul, one_smul, CharTwo.neg_eq]; simp [Matrix.transpose_apply]

def rep {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) : Matrix (Fin n) (Fin n) R :=
  (M.updateRow i (Pi.single k 1)).updateRow j (Pi.single l 1)

theorem rep_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) (hij : i ≠ j)
    (π : Perm (Fin n)) :
    (if π i = k ∧ π j = l then ∏ h, M h (π h) else 0) = M i k * M j l * ∏ h, rep M i j k l h (π h) := by
  by_cases hc : π i = k ∧ π j = l
  · rw [if_pos hc]
    obtain ⟨hk, hl⟩ := hc
    have hfac : ∀ h, M h (π h) = rep M i j k l h (π h) *
        ((if h = i then M i k else 1) * (if h = j then M j l else 1)) := by
      intro h
      by_cases h1 : h = i
      · subst h1; simp [rep, Matrix.updateRow_apply, hij, hk]
      · by_cases h2 : h = j
        · subst h2; simp [rep, Matrix.updateRow_apply, h1, hl]
        · simp [rep, Matrix.updateRow_apply, h1, h2]
    rw [prod_congr rfl fun h _ => hfac h, prod_mul_distrib, prod_mul_distrib]
    simp [Finset.prod_ite_eq']
    ring
  · rw [if_neg hc]
    have : ∏ h, rep M i j k l h (π h) = 0 := by
      by_cases hk : π i = k
      · have hl : π j ≠ l := fun hl => hc ⟨hk, hl⟩
        exact prod_eq_zero (mem_univ j) (by simp [rep, Matrix.updateRow_apply, hl])
      · exact prod_eq_zero (mem_univ i) (by
          simp [rep, Matrix.updateRow_apply, hk, hij])
    rw [this, mul_zero]

theorem restricted_sum [CharP R 2] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n)
    (hij : i ≠ j) :
    ∑ π : Perm (Fin n), (if π i = k ∧ π j = l then ∏ h, M h (π h) else 0) =
      M i k * M j l * (rep M i j k l).det := by
  rw [det_char2, mul_sum]
  exact sum_congr rfl fun π _ => rep_prod M i j k l hij π


theorem pick2 {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) (P : R) :
    (∑ k, ∑ l, if i < j ∧ l < k then (if π i = k ∧ π j = l then P else 0) else 0) =
      if i < j ∧ π j < π i then P else 0 := by
  rw [Finset.sum_eq_single (π i), Finset.sum_eq_single (π j)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    simp [Ne.symm hk]
  · simp

theorem phi_expand [CharP R 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ l < k then
      ∑ π : Perm (Fin n), (if π i = k ∧ π j = l then ∏ h, A h (π h) else 0) else 0 := by
  rw [phi_eq_sum]
  have pw : ∀ π : Perm (Fin n), (if Perm.sign π = -1 then ∏ h, A h (π h) else 0) =
      ∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l < k then
        (if π i = k ∧ π j = l then ∏ h, A h (π h) else 0) else 0) := by
    intro π
    have : (if Perm.sign π = -1 then ∏ h, A h (π h) else 0) =
        (if Perm.sign π = -1 then (1:R) else 0) * ∏ h, A h (π h) := by split_ifs <;> simp
    rw [this, odd_ind, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pick2]; split_ifs <;> simp
  simp_rw [pw]
  rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) (i j k l : Fin n)
    (hij : i ≠ j) :
    (rep A i j k l).det = A.det * (A⁻¹ k i * A⁻¹ l j - A⁻¹ k j * A⁻¹ l i) := by
  set B := A⁻¹ with hB
  let U : Matrix (Fin n) (Fin 2) R := Matrix.of fun y c =>
    if c = 0 then (if y = i then 1 else 0) else (if y = j then 1 else 0)
  let V : Matrix (Fin 2) (Fin n) R := Matrix.of fun c x =>
    if c = 0 then (Pi.single k (1:R) : Fin n → R) x - A i x else (Pi.single l (1:R) : Fin n → R) x - A j x
  have hrep : rep A i j k l = A + U * V := by
    ext y x
    simp only [rep, Matrix.updateRow_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      U, V, Matrix.of_apply]
    by_cases h2 : y = j
    · subst h2; simp [Ne.symm hij]
    · by_cases h1 : y = i
      · subst h1; simp [h2]
      · simp [h1, h2]
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA
  have key : ∀ (r : Fin n) (e : Fin n) (m : Fin n),
      ∑ x, ((Pi.single e (1:R) : Fin n → R) x - A r x) * B x m = B e m - (if r = m then 1 else 0) := by
    intro r e m
    have h1 : ∑ x, A r x * B x m = (A * B) r m := by simp [Matrix.mul_apply]
    rw [hAB, Matrix.one_apply] at h1
    simp only [sub_mul, sum_sub_distrib, h1]
    simp [Pi.single_apply]
  have hVB : ∀ c m, (V * B) c m = if c = 0 then B k m - (if i = m then 1 else 0)
      else B l m - (if j = m then 1 else 0) := by
    intro c m
    rw [Matrix.mul_apply]
    by_cases hc : c = 0
    · simp only [hc, V, Matrix.of_apply, if_true]; exact key i k m
    · simp only [hc, V, Matrix.of_apply, if_false]; exact key j l m
  have h0 : ∀ c, (V * B * U) c 0 = (V * B) c i := by
    intro c; rw [Matrix.mul_apply]; simp [U]
  have h1 : ∀ c, (V * B * U) c 1 = (V * B) c j := by
    intro c; rw [Matrix.mul_apply]; simp [U]
  rw [hrep, Matrix.det_add_mul U V hA, ← hB, Matrix.det_fin_two]
  simp only [Matrix.add_apply, h0, h1, hVB, Matrix.one_apply]
  simp [hij, Ne.symm hij]

theorem pair_sum {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (w : Perm (Fin n) → R)
    (hw : ∀ π, w (π * swap p q) = w π) :
    ∑ π : Perm (Fin n), (if Perm.sign π = -1 then w π else 0) =
      ∑ π : Perm (Fin n), (if π p < π q then w π else 0) := by
  have split : ∀ π : Perm (Fin n), (if Perm.sign π = -1 then w π else 0) =
      (if Perm.sign π = -1 ∧ π p < π q then w π else 0) +
        (if Perm.sign π = -1 ∧ π q < π p then w π else 0) := by
    intro π
    have hne : π p ≠ π q := fun h => hpq (π.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  rw [sum_congr rfl fun π _ => split π, sum_add_distrib]
  have h2 : ∑ π : Perm (Fin n), (if Perm.sign π = -1 ∧ π q < π p then w π else 0) =
      ∑ π : Perm (Fin n), (if Perm.sign π = 1 ∧ π p < π q then w π else 0) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap p q))]
    refine sum_congr rfl fun π _ => ?_
    simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_swap hpq, Perm.mul_apply,
      swap_apply_left, swap_apply_right, hw]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  rw [h2, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]

theorem prod_eq_of_two {n : ℕ} (f g : Fin n → R) (p q : Fin n) (hpq : p ≠ q)
    (hrest : ∀ h, h ≠ p → h ≠ q → f h = g h) (hpq' : f p * f q = g p * g q) :
    ∏ h, f h = ∏ h, g h := by
  have hq : q ∈ (univ : Finset (Fin n)).erase p := by simp [Ne.symm hpq]
  rw [← mul_prod_erase _ f (mem_univ p), ← mul_prod_erase _ f hq,
    ← mul_prod_erase _ g (mem_univ p), ← mul_prod_erase _ g hq, ← mul_assoc, ← mul_assoc, hpq']
  congr 1
  refine prod_congr rfl fun h hh => ?_
  simp only [mem_erase] at hh
  exact hrest h hh.2.1 hh.1

theorem sum_lt_pairs {n : ℕ} (f : Fin n → Fin n → R) :
    ∑ j, ∑ k, (if j < k then f j k + f k j else 0) = ∑ j, ∑ k, f j k - ∑ j, f j j := by
  have e1 : ∑ j, ∑ k, (if j < k then f j k + f k j else 0) =
      ∑ j, ∑ k, (if j < k then f j k else 0) + ∑ j, ∑ k, (if k < j then f j k else 0) := by
    have : ∑ j, ∑ k, (if j < k then f k j else 0) = ∑ j, ∑ k, (if k < j then f j k else 0) :=
      Finset.sum_comm
    rw [← this, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e2 : ∑ j, ∑ k, f j k = ∑ j, ∑ k, (if j < k then f j k else 0) +
      ∑ j, ∑ k, (if k < j then f j k else 0) + ∑ j, f j j := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, show f j j = ∑ k, (if j = k then f j k else 0) by simp,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt.2 h.le, ne_of_lt h]
    · subst h; simp
    · simp [h, not_lt.2 h.le, Ne.symm (ne_of_lt h)]
  rw [e1, e2]; ring

theorem equal_row_identity' [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det)
    (p q : Fin n) (hpq : p ≠ q) (t : R) :
    phi (fun i j => if i = q then t * A p j else A i j) =
      t * A.det * ∑ j, (A p j)^2 * A⁻¹ j p * A⁻¹ j q := by
  set N : Matrix (Fin n) (Fin n) R := fun i j => if i = q then t * A p j else A i j with hN
  set B := A⁻¹ with hB
  rw [phi_eq_sum]
  rw [pair_sum p q hpq (fun π => ∏ h, N h (π h))]
  swap
  · intro π
    refine prod_eq_of_two _ _ p q hpq (fun h h1 h2 => ?_) ?_
    · simp [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    · simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hN, if_neg hpq, if_true]
      ring
  -- collapse to pairs of columns
  have hcol : ∀ π : Perm (Fin n), (if π p < π q then ∏ h, N h (π h) else 0) =
      ∑ j, ∑ k, (if j < k then (if π p = j ∧ π q = k then ∏ h, N h (π h) else 0) else 0) := by
    intro π
    rw [Finset.sum_eq_single (π p), Finset.sum_eq_single (π q)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
    · intro j _ hj; refine sum_eq_zero fun k _ => ?_; simp [Ne.symm hj]
    · simp
  rw [sum_congr rfl fun π _ => hcol π, Finset.sum_comm]
  have hrep : ∀ j k, rep N p q j k = rep A p q j k := by
    intro j k; ext x y
    simp only [rep, Matrix.updateRow_apply]
    by_cases h1 : x = q
    · simp [h1]
    · by_cases h2 : x = p
      · simp [h2]
      · simp [h1, h2, hN]
  have step : ∀ j k, ∑ π : Perm (Fin n), (if j < k then (if π p = j ∧ π q = k then
      ∏ h, N h (π h) else 0) else 0) =
      t * A.det * (if j < k then A p j * A p k * B j p * B k q + A p k * A p j * B k p * B j q
        else 0) := by
    intro j k
    by_cases hjk : j < k
    · simp only [if_pos hjk]
      rw [restricted_sum N p q j k hpq, hrep, jacobi A hA p q j k hpq, ← hB, CharTwo.sub_eq_add]
      simp only [hN, if_neg hpq, if_true]
      ring
    · simp [hjk]
  simp_rw [Finset.sum_comm (γ := Perm (Fin n)), step, ← mul_sum]
  rw [sum_lt_pairs (fun j k => A p j * A p k * B j p * B k q)]
  have hAB : ∑ k, A p k * B k q = 0 := by
    have : (A * B) p q = 0 := by rw [Matrix.mul_nonsing_inv A hA]; simp [hpq]
    simpa [Matrix.mul_apply] using this
  have hsplit : ∑ j, ∑ k, A p j * A p k * B j p * B k q =
      (∑ j, A p j * B j p) * ∑ k, A p k * B k q := by
    rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  rw [hsplit, hAB, mul_zero, zero_sub, CharTwo.neg_eq]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

theorem pderiv_prod_zero {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) (s : Finset (Fin n))
    (hs : i ∉ s) :
    MvPolynomial.pderiv (i, j) (∏ h ∈ s, (MvPolynomial.X (h, π h) : MvPolynomial (Fin n × Fin n) R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih (fun h => hs (mem_insert_of_mem h)),
      MvPolynomial.pderiv_X]
    have hai : a ≠ i := fun h => hs (h ▸ mem_insert_self a s)
    simp [Pi.single_apply, hai]

theorem pderiv_prod {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (∏ h, (MvPolynomial.X (h, π h) : MvPolynomial (Fin n × Fin n) R)) =
      if π i = j then ∏ h ∈ univ.erase i, MvPolynomial.X (h, π h) else 0 := by
  rw [← mul_prod_erase univ _ (mem_univ i), Derivation.leibniz,
    pderiv_prod_zero π i j _ (notMem_erase i univ), MvPolynomial.pderiv_X]
  by_cases h : π i = j
  · simp [h]
  · simp [Pi.single_apply, h]

theorem gradient_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient A j i = ∑ π : Perm (Fin n), (if Perm.sign π = -1 then
      (if π i = j then ∏ h ∈ univ.erase i, A h (π h) else 0) else 0) := by
  unfold OddPermSum.Evaluation.gradient oddPolynomial
  rw [map_sum, map_sum]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with h1 h2 h2
  · rw [pderiv_prod, if_pos h2]; simp
  · rw [pderiv_prod, if_neg h2]; simp
  all_goals simp

theorem mul_gradient {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (p q : Fin n) :
    (A * gradient A) p q = phi (A.updateRow q (A p)) := by
  rw [Matrix.mul_apply, phi_eq_sum]
  simp_rw [gradient_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ q)]
  split_ifs with h
  · rw [Finset.sum_eq_single (π q)]
    · simp only [if_true, Matrix.updateRow_self]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      rw [Matrix.updateRow_ne (ne_of_mem_erase hx)]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp

theorem invertible_gradient_formula' [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    gradient A = A.det • (A⁻¹ * gradientCoefficient A A⁻¹ * A⁻¹) +
      (phi A + A.det) • A⁻¹ := by
  set B := A⁻¹ with hB
  set C := gradientCoefficient A B with hC
  have hH : A * gradient A = A.det • (C * B) + (phi A + A.det) • (1 : Matrix (Fin n) (Fin n) R) := by
    ext p q
    rw [mul_gradient]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.updateRow_eq_self, if_pos rfl]
      have h1 : (C * B) p p = 1 := by
        have hAB : ∑ j, A p j * B j p = 1 := by
          have : (A * B) p p = 1 := by rw [Matrix.mul_nonsing_inv A hA]; simp
          simpa [Matrix.mul_apply] using this
        have : (C * B) p p = (∑ j, A p j * B j p) ^ 2 := by
          rw [sum_pow_char, Matrix.mul_apply]
          refine sum_congr rfl fun j _ => ?_
          simp only [hC, gradientCoefficient]; ring
        rw [this, hAB, one_pow]
      rw [h1, mul_one, mul_one, ← add_assoc, add_comm (A.det) (phi A), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · have hrow : A.updateRow q (A p) = fun i j => if i = q then 1 * A p j else A i j := by
        ext i j; by_cases h : i = q
        · subst h; simp
        · simp [Matrix.updateRow_ne h, h]
      rw [hrow, equal_row_identity' n A hA p q hpq 1, if_neg hpq, mul_zero, add_zero, one_mul,
        Matrix.mul_apply]
      congr 1
  have : gradient A = B * (A * gradient A) := (Matrix.nonsing_inv_mul_cancel_left (A := A) (gradient A) hA).symm
  rw [this, hH, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]

end OPS.MB

open OddPermSum.Evaluation

theorem solution {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det)
    (p q : Fin n) (hpq : p ≠ q) (t : R) :
    phi (fun i j => if i = q then t * A p j else A i j) =
      t * A.det * ∑ j, (A p j)^2 * A⁻¹ j p * A⁻¹ j q :=
  OPS.MB.equal_row_identity' n A hA p q hpq t
