-- Prove2me | solution 1 for ChoresWMMS.gap_lp_small_rational_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:27:52.454535+00:00
-- url     : https://prove2.me/submissions/45c3498b-6422-4cd5-8ffc-820303bfab1f

import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible

open Finset Matrix

namespace GLB

abbrev Row (n m : ℕ) := (Fin n × Fin m) ⊕ Fin m ⊕ Fin m ⊕ (Fin n × Fin m) ⊕ Fin n

def entry {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ) :
    Row n m → Fin n × Fin m → ℚ
  | Sum.inl q, p => if p = q then -1 else 0
  | Sum.inr (Sum.inl j), p => if p.2 = j then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl j)), p => if p.2 = j then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))), p => if p = q ∧ T q.1 < v q.1 q.2 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))), p => if p.1 = i then v i p.2 else 0

def rhs {n m : ℕ} (T : Fin n → ℚ) : Row n m → ℚ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => T i

def A {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ) : Matrix (Row n m) (Fin n × Fin m) ℚ :=
  Matrix.of (entry v T)

section
variable {K : Type} [Field K] [CharZero K] {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ)
  (x : Fin n × Fin m → K)

theorem row_nonneg (q : Fin n × Fin m) :
    ∑ p, ((entry v T (Sum.inl q) p : ℚ) : K) * x p = - x q := by
  simp only [entry, apply_ite (fun z : ℚ => (z : K)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem row_up (j : Fin m) :
    ∑ p, ((entry v T (Sum.inr (Sum.inl j)) p : ℚ) : K) * x p = ∑ i, x (i, j) := by
  simp only [entry, apply_ite (fun z : ℚ => (z : K)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type]; simp [Finset.sum_ite_eq']

theorem row_low (j : Fin m) :
    ∑ p, ((entry v T (Sum.inr (Sum.inr (Sum.inl j))) p : ℚ) : K) * x p = - ∑ i, x (i, j) := by
  simp only [entry, apply_ite (fun z : ℚ => (z : K)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type]; simp [Finset.sum_ite_eq']

theorem row_forb (q : Fin n × Fin m) :
    ∑ p, ((entry v T (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) p : ℚ) : K) * x p =
      if T q.1 < v q.1 q.2 then x q else 0 := by
  by_cases h : T q.1 < v q.1 q.2
  · simp only [entry, apply_ite (fun z : ℚ => (z : K)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
    simp [h, Finset.sum_ite_eq']
  · simp [entry, h]

theorem row_load (i : Fin n) :
    ∑ p, ((entry v T (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) p : ℚ) : K) * x p =
      ∑ j, (v i j : K) * x (i, j) := by
  simp only [entry, apply_ite (fun z : ℚ => (z : K)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type]; simp [Finset.sum_ite_eq']

end

theorem exists_bound {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) (b : ι → ℚ) :
    ∃ B : ℕ, 1 ≤ B ∧ (∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B) ∧
      (∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B) := by
  refine ⟨1 + ∑ i, ∑ j, ((A i j).num.natAbs + (A i j).den) +
    ∑ i, ((b i).num.natAbs + (b i).den), by omega, fun i j => ?_, fun i => ?_⟩
  · have h1 : (A i j).num.natAbs + (A i j).den ≤ ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun j => (A i j).num.natAbs + (A i j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, ((A i j).num.natAbs + (A i j).den) ≤
        ∑ i, ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun i => ∑ j, ((A i j).num.natAbs + (A i j).den))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have h1 : (b i).num.natAbs + (b i).den ≤ ∑ i, ((b i).num.natAbs + (b i).den) :=
      Finset.single_le_sum (f := fun i => (b i).num.natAbs + (b i).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

end GLB

open GLB

theorem solution {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ) (B : ℕ) (hB1 : 1 ≤ B)
    (hv : ∀ i j, (v i j).num.natAbs ≤ B ∧ (v i j).den ≤ B)
    (hT : ∀ i, (T i).num.natAbs ≤ B ∧ (T i).den ≤ B)
    (hfeas : ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → (v i j : ℝ) ≤ T i) ∧ (∀ i, ∑ j, (v i j : ℝ) * x i j ≤ T i)) :
    ∃ x : Fin n → Fin m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → v i j ≤ T i) ∧ (∀ i, ∑ j, v i j * x i j ≤ T i) ∧
      (∀ i j, (x i j).num.natAbs ≤ (n * m).factorial * (B ^ (n * m + 2)) ^ (n * m) ∧
        (x i j).den ≤ (n * m).factorial * (B ^ (n * m + 2)) ^ (n * m)) := by
  obtain ⟨x, hx0, hx1, hxs, hxl⟩ := hfeas
  have hBA : ∀ r p, (GLB.A v T r p).num.natAbs ≤ B ∧ (GLB.A v T r p).den ≤ B := by
    intro r p
    simp only [GLB.A, Matrix.of_apply]
    rcases r with q | j | j | q | i <;> simp only [entry] <;> split_ifs <;> simp [hB1, hv, hT]
  have hBb : ∀ r : Row n m, (rhs T r).num.natAbs ≤ B ∧ (rhs T r).den ≤ B := by
    intro r
    rcases r with q | j | j | q | i <;> simp [rhs, hB1, hT]
  have hne : ∃ y : Fin n × Fin m → ℝ,
      ((GLB.A v T).map (fun z : ℚ => (z : ℝ))) *ᵥ y ≤ fun r => ((rhs T r : ℚ) : ℝ) := by
    refine ⟨fun p => x p.1 p.2, fun r => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, GLB.A, Matrix.of_apply]
    rcases r with q | j | j | q | i
    · rw [row_nonneg]; simp [rhs]; exact hx0 q.1 q.2
    · rw [row_up]; simp [rhs, hx1 j]
    · rw [row_low]; simp [rhs, hx1 j]
    · rw [row_forb]; simp only [rhs, Rat.cast_zero]
      split_ifs with h
      · by_contra hc; push Not at hc
        have := hxs q.1 q.2 hc
        have h' : ((T q.1 : ℚ) : ℝ) < (v q.1 q.2 : ℝ) := by exact_mod_cast h
        linarith
      · exact le_rfl
    · rw [row_load]; simp only [rhs]; exact hxl i
  obtain ⟨y, hy, hysz⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℝ) (GLB.A v T) (rhs T) hB1 hBA hBb hne
  have hrow : ∀ r, ∑ p, ((entry v T r p : ℚ) : ℚ) * y p ≤ rhs T r := by
    intro r
    have := hy r
    simpa [Matrix.mulVec, dotProduct, GLB.A] using this
  have hnn : ∀ i j, 0 ≤ y (i, j) := by
    intro i j; have := hrow (Sum.inl (i, j)); rw [show ∑ p, entry v T (Sum.inl (i, j)) p * y p = - y (i, j) from (by have e := row_nonneg (K := ℚ) v T y (i, j); simp only [Rat.cast_id] at e; exact e)] at this; simp [rhs] at this
    linarith
  refine ⟨fun i j => y (i, j), hnn, fun j => ?_, fun i j hpos => ?_, fun i => ?_, fun i j => ?_⟩
  · have h1 := hrow (Sum.inr (Sum.inl j)); rw [show ∑ p, entry v T (Sum.inr (Sum.inl j)) p * y p = ∑ i, y (i, j) from (by have e := row_up (K := ℚ) v T y j; simp only [Rat.cast_id] at e; exact e)] at h1
    have h2 := hrow (Sum.inr (Sum.inr (Sum.inl j))); rw [show ∑ p, entry v T (Sum.inr (Sum.inr (Sum.inl j))) p * y p = - ∑ i, y (i, j) from (by have e := row_low (K := ℚ) v T y j; simp only [Rat.cast_id] at e; exact e)] at h2
    simp only [rhs] at h1 h2
    linarith
  · have h := hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))); rw [show ∑ p, entry v T (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) p * y p = if T i < v i j then y (i, j) else 0 from (by have e := row_forb (K := ℚ) v T y (i, j); simp only [Rat.cast_id] at e; exact e)] at h
    simp only [rhs] at h
    by_contra hc; push Not at hc
    rw [if_pos hc] at h
    exact absurd hpos (not_lt.mpr h)
  · have h := hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))); rw [show ∑ p, entry v T (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) p * y p = ∑ j, v i j * y (i, j) from (by have e := row_load (K := ℚ) v T y i; simp only [Rat.cast_id] at e; exact e)] at h
    simpa [rhs] using h
  · have := hysz (i, j)
    simpa [Fintype.card_prod, Fintype.card_fin] using this
