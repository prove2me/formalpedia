-- Prove2me | solution 1 for TDHamSim.QueryOptimal.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:57:17.347517+00:00
-- url     : https://prove2.me/submissions/aeeba2ba-7dee-40ae-8fd7-2067e00dd62c

import Definitions.hex_f7.hex_9d.Def_TDHamSim_QueryOptimal_LCU
import Mathlib
section
namespace TDHamSim.QueryOptimal.Dev.Fold

/-- foldl over `List.ofFn` as a recursion on prefixes. -/
theorem foldl_ofFn_take {M : Type} {J : ℕ} (f : Fin J → M) (g : M → M → M) (init : M) (k : ℕ)
    (hk : k ≤ J) :
    ((List.ofFn f).take k).foldl g init =
      Nat.rec (motive := fun _ => M) init
        (fun i acc => if h : i < J then g acc (f ⟨i, h⟩) else acc) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < J := hk
    rw [List.take_add_one, List.foldl_append, ih (by omega)]
    simp [List.getElem?_ofFn, hk']

theorem foldl_ofFn {M : Type} {J : ℕ} (f : Fin J → M) (g : M → M → M) (init : M) :
    (List.ofFn f).foldl g init =
      Nat.rec (motive := fun _ => M) init
        (fun i acc => if h : i < J then g acc (f ⟨i, h⟩) else acc) J := by
  have := foldl_ofFn_take f g init J le_rfl
  rwa [List.take_of_length_le (by simp)] at this

end TDHamSim.QueryOptimal.Dev.Fold
end

section
namespace TDHamSim.QueryOptimal.Dev.L6

open Matrix TDHamSim.QueryOptimal

/-- closed form of the product of the first `k` update matrices -/
noncomputable def PK (J a n : ℕ) (w : ℝ) (k : ℕ) : Mat (Space J a n)
  | Sum.inl x, Sum.inl y => if x = y then (cosine w : ℂ) ^ k else 0
  | Sum.inl x, Sum.inr y =>
      if y.1.val < k then -Complex.I * sine w * (cosine w : ℂ) ^ (k - 1 - y.1.val) *
        (iota a n).conjTranspose x y.2 else 0
  | Sum.inr x, Sum.inl y =>
      if x.1.val < k then sine w * (cosine w : ℂ) ^ x.1.val * iota a n x.2 y else 0
  | Sum.inr x, Sum.inr y =>
      if x.1 = y.1 then
        (if x.1.val < k then (Complex.I • ((cosine w : ℂ) • ancProj a n + 1 - ancProj a n)) x.2 y.2
          else (1 : Mat (Bits a × Bits n)) x.2 y.2)
      else if y.1.val < x.1.val ∧ x.1.val < k then
        -Complex.I * sine w ^ 2 * (cosine w : ℂ) ^ (x.1.val - y.1.val - 1) * ancProj a n x.2 y.2
      else 0

theorem PK_zero (J a n : ℕ) (w : ℝ) : PK J a n w 0 = 1 := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;> simp [PK, Matrix.one_apply, Prod.ext_iff, ite_and]


theorem rowL (J a n : ℕ) (w : ℝ) (k : Fin J) (M : Mat (Space J a n)) (x : Bits n)
    (y : Space J a n) :
    (update J a n w k * M) (Sum.inl x) y = (cosine w : ℂ) * M (Sum.inl x) y +
      ∑ u : Bits a × Bits n, (-Complex.I * sine w * (iota a n).conjTranspose x u) * M (Sum.inr (k, u)) y := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, update]
  simp [ite_mul, Finset.sum_ite_eq]


theorem rowR (J a n : ℕ) (w : ℝ) (k i : Fin J) (u : Bits a × Bits n) (M : Mat (Space J a n))
    (y : Space J a n) :
    (update J a n w k * M) (Sum.inr (i, u)) y =
      if i = k then
        (∑ z : Bits n, (sine w : ℂ) * iota a n u z * M (Sum.inl z) y) +
        ∑ v : Bits a × Bits n, (Complex.I • ((cosine w : ℂ) • ancProj a n + 1 - ancProj a n)) u v *
          M (Sum.inr (k, v)) y
      else M (Sum.inr (i, u)) y := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, update]
  by_cases h : i = k
  · subst h
    simp [ite_mul, Finset.sum_ite_eq]
  · simp [h, ite_mul, Finset.sum_ite_eq]
    simp [Matrix.one_apply, Prod.ext_iff, ite_and, mul_ite, Finset.sum_ite_eq]


theorem step_LL (J a n : ℕ) (w : ℝ) (k : Fin J) (x y : Bits n) :
    (update J a n w k * PK J a n w k.val) (Sum.inl x) (Sum.inl y) =
      PK J a n w (k.val + 1) (Sum.inl x) (Sum.inl y) := by
  rw [rowL]
  simp [PK, pow_succ, mul_comm]

theorem step_LR (J a n : ℕ) (w : ℝ) (k : Fin J) (x : Bits n) (j : Fin J) (v : Bits a × Bits n) :
    (update J a n w k * PK J a n w k.val) (Sum.inl x) (Sum.inr (j, v)) =
      PK J a n w (k.val + 1) (Sum.inl x) (Sum.inr (j, v)) := by
  rw [rowL]
  simp only [PK]
  rcases lt_trichotomy j k with h | h | h
  · have h' : j.val < k.val := h
    have e : k.val - j.val = (k.val - 1 - j.val) + 1 := by omega
    have hne : k ≠ j := ne_of_gt h
    simp [h, h'.le, hne, e, pow_succ, Matrix.one_apply]
    ring
  · subst h
    simp [Matrix.one_apply, Prod.ext_iff]
    simp only [← Prod.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have h' : k.val < j.val := h
    have hne : k ≠ j := ne_of_lt h
    have h1 : ¬ j < k := not_lt.2 h.le
    have h2 : ¬ j ≤ k := not_le.2 h
    simp [h1, h2, hne, Matrix.one_apply]


theorem step_RL (J a n : ℕ) (w : ℝ) (k i : Fin J) (u : Bits a × Bits n) (y : Bits n) :
    (update J a n w k * PK J a n w k.val) (Sum.inr (i, u)) (Sum.inl y) =
      PK J a n w (k.val + 1) (Sum.inr (i, u)) (Sum.inl y) := by
  rw [rowR]
  simp only [PK]
  by_cases h : i = k
  · subst h
    simp
    ring
  · have hv : i.val ≠ k.val := fun e => h (Fin.ext e)
    have e : (i.val < k.val + 1) ↔ i.val < k.val := by omega
    simp [h, e]

theorem step_RR (J a n : ℕ) (w : ℝ) (k i j : Fin J) (u v : Bits a × Bits n) :
    (update J a n w k * PK J a n w k.val) (Sum.inr (i, u)) (Sum.inr (j, v)) =
      PK J a n w (k.val + 1) (Sum.inr (i, u)) (Sum.inr (j, v)) := by
  rw [rowR]
  simp only [PK]
  by_cases h : i = k
  · subst h
    simp
    have hP : ancProj a n u v = ∑ x, iota a n u x * (starRingEnd ℂ) (iota a n v x) := by
      simp [ancProj, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsum : ∑ x, (sine w : ℂ) * iota a n u x *
        (Complex.I * (sine w : ℂ) * (cosine w : ℂ) ^ (i.val - 1 - j.val) * (starRingEnd ℂ) (iota a n v x)) =
        Complex.I * (sine w : ℂ) ^ 2 * (cosine w : ℂ) ^ (i.val - 1 - j.val) * ancProj a n u v := by
      rw [hP, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [hsum]
    by_cases hji : j < i
    · have hne : i ≠ j := ne_of_gt hji
      have e : i.val - j.val - 1 = i.val - 1 - j.val := by omega
      simp [hji, hne, e, Matrix.one_apply]
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply, Prod.ext_iff]
        simp only [← Prod.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · simp [hji, hij]
  · have hv : i.val ≠ k.val := fun e => h (Fin.ext e)
    have e : (i.val < k.val + 1) ↔ i.val < k.val := by omega
    simp [h, e]

theorem step_all (J a n : ℕ) (w : ℝ) (k : Fin J) :
    update J a n w k * PK J a n w k.val = PK J a n w (k.val + 1) := by
  ext x y
  rcases x with x | ⟨i, u⟩ <;> rcases y with y | ⟨j, v⟩
  · exact step_LL J a n w k x y
  · exact step_LR J a n w k x j v
  · exact step_RL J a n w k i u y
  · exact step_RR J a n w k i j u v

theorem updates_eq (J a n : ℕ) (w : ℝ) : updates J a n w = PK J a n w J := by
  unfold updates
  rw [Dev.Fold.foldl_ofFn]
  have : ∀ k, k ≤ J → (Nat.rec (motive := fun _ => Mat (Space J a n)) 1
        (fun i acc => if h : i < J then (fun acc R => R * acc) acc (update J a n w ⟨i, h⟩) else acc) k)
        = PK J a n w k := by
    intro k
    induction k with
    | zero => intro _; exact (PK_zero J a n w).symm
    | succ k ih =>
      intro hk
      have hk' : k < J := hk
      simp only [dif_pos hk']
      rw [ih (by omega)]
      exact step_all J a n w ⟨k, hk'⟩
  exact this J le_rfl

theorem upd_rr (J a n : ℕ) (w : ℝ) (x z : Priv J a n) :
    updates J a n w (Sum.inr x) (Sum.inr z) = Complex.I * ((1 : Mat (Priv J a n)) x z - delta J a n w x z) := by
  rw [updates_eq]
  rcases x with ⟨i, u⟩
  rcases z with ⟨j, v⟩
  simp only [PK, delta]
  have hi : i.val < J := i.2
  by_cases h : i = j
  · subst h
    simp [hi, Matrix.one_apply, Prod.ext_iff]
    ring
  · have h' : ¬ (i.val = j.val) := fun e => h (Fin.ext e)
    simp [h, hi, Matrix.one_apply, Prod.ext_iff, h']
    by_cases hji : j < i
    · have hji' : j.val < i.val := hji
      simp [hji, hji']
      ring
    · have hji' : ¬ j.val < i.val := hji
      simp [hji, hji']

end TDHamSim.QueryOptimal.Dev.L6

namespace TDHamSim.QueryOptimal

theorem chk_lemma_6 {n a : ℕ} (m : ℕ) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hO : ∀ j, (O j).IsHermitian ∧ IsUnitary (O j)) :
    privateBlock w O = Complex.I • ((1 - delta (2^m) a n w) * hamT O) := by
  ext x y
  unfold privateBlock transducer
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, querySum, Matrix.fromBlocks, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.sub_apply, Dev.L6.upd_rr, mul_sub, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  ring

end TDHamSim.QueryOptimal
end

theorem solution : type_of% @TDHamSim.QueryOptimal.chk_lemma_6 := @TDHamSim.QueryOptimal.chk_lemma_6
