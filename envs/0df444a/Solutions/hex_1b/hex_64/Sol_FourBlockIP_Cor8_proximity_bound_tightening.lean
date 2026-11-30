-- Prove2me | solution 1 for FourBlockIP.Cor8.proximity_bound_tightening
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:37.483072+00:00
-- url     : https://prove2.me/submissions/8c90a6ca-fb14-4a8e-89d0-413881a37247

import Theorems.hex_3f.hex_2a.Thm_NUS_abs_det_le_prod_euclidean_row_norm
import Theorems.hex_2c.hex_69.Thm_CookSensitivity_ChvatalRank_lp_ip_proximity
section
open Matrix
namespace FourBlockIP.Cor8Aux
theorem det_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (D : ℕ)
    (hM : ∀ i j, |M i j| ≤ (D : ℤ)) :
    ((M.det.natAbs : ℕ) : ℝ) ≤ (Real.sqrt k * D) ^ k := by
  have hcast : ((M.det : ℤ) : ℝ) = (M.map (Int.cast : ℤ → ℝ)).det := by
    have := RingHom.map_det (Int.castRingHom ℝ) M
    simpa using this
  rw [Nat.cast_natAbs, Int.cast_abs, hcast]
  refine (NUS.abs_det_le_prod_euclidean_row_norm _).trans ?_
  have hrow : ∀ i, ‖(WithLp.toLp 2 ((M.map (Int.cast : ℤ → ℝ)) i) : EuclideanSpace ℝ (Fin k))‖
      ≤ Real.sqrt k * D := by
    intro i
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ j, ‖(WithLp.toLp 2 ((M.map (Int.cast : ℤ → ℝ)) i) :
        EuclideanSpace ℝ (Fin k)) j‖ ^ 2 ≤ (k : ℝ) * (D : ℝ) ^ 2 := by
      calc ∑ j, ‖(WithLp.toLp 2 ((M.map (Int.cast : ℤ → ℝ)) i) :
            EuclideanSpace ℝ (Fin k)) j‖ ^ 2
          ≤ ∑ _j : Fin k, (D : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            simp only [Matrix.map_apply, Real.norm_eq_abs, sq_abs]
            have h1 : |((M i j : ℤ) : ℝ)| ≤ (D : ℝ) := by
              rw [← Int.cast_abs]; exact_mod_cast hM i j
            have h0 : 0 ≤ |((M i j : ℤ) : ℝ)| := abs_nonneg _
            nlinarith [sq_abs ((M i j : ℤ) : ℝ)]
        _ = (k : ℝ) * (D : ℝ) ^ 2 := by simp
    calc Real.sqrt (∑ j, ‖(WithLp.toLp 2 ((M.map (Int.cast : ℤ → ℝ)) i) :
          EuclideanSpace ℝ (Fin k)) j‖ ^ 2) ≤ Real.sqrt ((k : ℝ) * (D : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hs
      _ = Real.sqrt k * D := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  calc ∏ i, ‖(WithLp.toLp 2 ((M.map (Int.cast : ℤ → ℝ)) i) : EuclideanSpace ℝ (Fin k))‖
      ≤ ∏ _i : Fin k, Real.sqrt k * D :=
        Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hrow i)
    _ = (Real.sqrt k * D) ^ k := by simp
theorem det_bound_mono {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (D : ℕ) (hD : 1 ≤ D) :
    (Real.sqrt k * D) ^ k ≤ (Real.sqrt N * D) ^ N := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N * D := by
    have : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast hk.trans hkN
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  calc (Real.sqrt k * D) ^ k ≤ (Real.sqrt N * D) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact Real.sqrt_le_sqrt (by exact_mod_cast hkN)
    _ ≤ (Real.sqrt N * D) ^ N := pow_le_pow_right₀ h1 hkN
end FourBlockIP.Cor8Aux
end
section
open Matrix
namespace FourBlockIP.Cor8Aux
open CookSensitivity.ChvatalRank
variable {m N : ℕ}
def rowT (A : Matrix (Fin m) (Fin N) ℤ) : (Fin m ⊕ Fin m) ⊕ (Fin N ⊕ Fin N) → Fin N → ℤ
  | .inl (.inl i), j => A i j
  | .inl (.inr i), j => -A i j
  | .inr (.inl k), j => if k = j then 1 else 0
  | .inr (.inr k), j => if k = j then -1 else 0
def rhsT (b : Fin m → ℤ) (l u : Fin N → ℤ) : (Fin m ⊕ Fin m) ⊕ (Fin N ⊕ Fin N) → ℚ
  | .inl (.inl i) => b i
  | .inl (.inr i) => -b i
  | .inr (.inl k) => u k
  | .inr (.inr k) => -l k
def eqv (m N : ℕ) : Fin (m + m + (N + N)) ≃ (Fin m ⊕ Fin m) ⊕ (Fin N ⊕ Fin N) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
def S (A : Matrix (Fin m) (Fin N) ℤ) : Matrix (Fin (m + m + (N + N))) (Fin N) ℤ :=
  Matrix.of fun r j => rowT A (eqv m N r) j
def rhs (b : Fin m → ℤ) (l u : Fin N → ℤ) : Fin (m + m + (N + N)) → ℚ :=
  fun r => rhsT b l u (eqv m N r)
theorem sum_ite_one (k : Fin N) (x : Fin N → ℚ) (a : ℤ) :
    ∑ j, (((if k = j then a else 0 : ℤ)) : ℚ) * x j = a * x k := by
  simp [apply_ite (Int.cast : ℤ → ℚ), ite_mul]
theorem mem_poly (A : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ) (l u : Fin N → ℤ)
    (x : Fin N → ℚ) :
    x ∈ polyhedron (S A) (rhs b l u) ↔
      (∀ i, ∑ j, (A i j : ℚ) * x j = b i) ∧ ∀ j, (l j : ℚ) ≤ x j ∧ x j ≤ u j := by
  have key : x ∈ polyhedron (S A) (rhs b l u) ↔
      ∀ s, ∑ j, ((rowT A s j : ℤ) : ℚ) * x j ≤ rhsT b l u s := by
    unfold polyhedron
    simp only [Set.mem_ofPred_eq, Pi.le_def]
    rw [← (eqv m N).forall_congr_right]
    apply forall_congr'
    intro r
    simp [S, rhs, mulVec, dotProduct]
  rw [key]
  simp only [Sum.forall, rowT, rhsT, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    neg_le_neg_iff, sum_ite_one, Int.cast_one, one_mul]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => le_antisymm (h1 i) (h2 i), fun j => ⟨?_, h3 j⟩⟩
    have := h4 j
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => (h1 i).le, fun i => (h1 i).ge⟩, fun j => (h2 j).2, fun j => ?_⟩
    linarith [(h2 j).1]
theorem S_entry_bound (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (r : Fin (m + m + (N + N))) (j : Fin N) : |S A r j| ≤ ((max Δ 1 : ℕ) : ℤ) := by
  have h1 : (Δ : ℤ) ≤ ((max Δ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left Δ 1
  have h2 : (1 : ℤ) ≤ ((max Δ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right Δ 1
  simp only [S, Matrix.of_apply]
  rcases eqv m N r with (i | i) | (k | k) <;> simp only [rowT]
  · exact (hA i j).trans h1
  · rw [abs_neg]; exact (hA i j).trans h1
  · split_ifs <;> simp
  · split_ifs <;> simp
theorem maxSubdet_S_le (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) :
    ((maxSubdet (S A) : ℕ) : ℝ) ≤ (Real.sqrt N * (max Δ 1 : ℕ)) ^ N := by
  set R := (Real.sqrt N * (max Δ 1 : ℕ)) ^ N
  have hR : 0 ≤ R := by positivity
  suffices h : maxSubdet (S A) ≤ ⌊R⌋₊ from
    (Nat.cast_le.mpr h).trans (Nat.floor_le hR)
  unfold maxSubdet
  refine Finset.sup_le fun k _ => Finset.sup_le fun f _ => Finset.sup_le fun g _ => ?_
  apply Nat.le_floor
  have hkN : k.val + 1 ≤ N := by
    have := k.isLt; have := min_le_right (m + m + (N + N)) N; omega
  refine (det_bound _ (max Δ 1) (fun i j => S_entry_bound A Δ hA _ _)).trans ?_
  exact det_bound_mono (by omega) hkN _ (le_max_right _ _)
theorem le_supNorm {k : ℕ} (x : Fin k → ℚ) (j : Fin k) : |x j| ≤ supNorm x := by
  unfold supNorm
  rw [Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩
theorem main (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (l u : Fin N → ℤ) (c : Fin N → ℚ)
    (y : Fin N → ℚ)
    (hy : (∀ i, ∑ j, (A i j : ℚ) * y j = b i) ∧ ∀ j, (l j : ℚ) ≤ y j ∧ y j ≤ u j)
    (hyopt : ∀ y' : Fin N → ℚ, (∀ i, ∑ j, (A i j : ℚ) * y' j = b i) →
      (∀ j, (l j : ℚ) ≤ y' j ∧ y' j ≤ u j) → ∑ j, c j * y j ≤ ∑ j, c j * y' j)
    (hfeas : ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ ∀ j, l j ≤ x j ∧ x j ≤ u j) :
    ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ x' : Fin N → ℤ, (∀ i, ∑ j, A i j * x' j = b i) → (∀ j, l j ≤ x' j ∧ x' j ≤ u j) →
        ∑ j, c j * (x j : ℚ) ≤ ∑ j, c j * (x' j : ℚ)) ∧
      ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ (N : ℝ) * (Real.sqrt N * (max Δ 1 : ℕ)) ^ N := by
  classical
  have castFeas : ∀ x : Fin N → ℤ, ((∀ i, ∑ j, A i j * x j = b i) ∧ ∀ j, l j ≤ x j ∧ x j ≤ u j) ↔
      (fun j => (x j : ℚ)) ∈ polyhedron (S A) (rhs b l u) := by
    intro x
    rw [mem_poly]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun j => ⟨by exact_mod_cast (h2 j).1, by exact_mod_cast (h2 j).2⟩⟩
      rw [← h1 i]; push_cast; rfl
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun j => ⟨by exact_mod_cast (h2 j).1, by exact_mod_cast (h2 j).2⟩⟩
      have := h1 i
      exact_mod_cast this
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain ⟨x, hx1, hx2⟩ := hfeas
    exact ⟨x, hx1, hx2, fun _ _ _ => by simp, fun j => j.elim0⟩
  have hS : S A ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ((eqv m N).symm (.inr (.inl ⟨0, hN⟩)))) ⟨0, hN⟩
    simp [S, rowT] at this
  have hint : ∃ x ∈ polyhedron (S A) (rhs b l u), IsIntegral x := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨_, (castFeas x).1 hx, fun i => ⟨x i, rfl⟩⟩
  have hdot : ∀ v : Fin N → ℚ, (-c) ⬝ᵥ v = -∑ j, c j * v j := by
    intro v; simp [dotProduct]
  have hLP : IsLPOptimal (S A) (rhs b l u) (-c) y := by
    refine ⟨(mem_poly A b l u y).2 hy, fun y' hy' => ?_⟩
    rw [hdot, hdot, neg_le_neg_iff]
    obtain ⟨h1, h2⟩ := (mem_poly A b l u y').1 hy'
    exact hyopt y' h1 h2
  obtain ⟨z, ⟨hzI, hzP, hzopt⟩, hzb⟩ :=
    (lp_ip_proximity (S A) hS (rhs b l u) (-c) hint ⟨y, hLP⟩).1 y hLP
  choose x hx using hzI
  have hzx : z = fun j => (x j : ℚ) := funext hx
  subst hzx
  obtain ⟨h1, h2⟩ := (castFeas x).2 hzP
  refine ⟨x, h1, h2, fun x' h1' h2' => ?_, fun j => ?_⟩
  · have := hzopt _ ((castFeas x').1 ⟨h1', h2'⟩) (fun i => ⟨x' i, rfl⟩)
    rw [hdot, hdot, neg_le_neg_iff] at this
    exact this
  · have hj : |y j - (x j : ℚ)| ≤ (N : ℚ) * (maxSubdet (S A) : ℚ) :=
      (le_supNorm (y - fun j => (x j : ℚ)) j).trans hzb
    have hj' : |(y j : ℝ) - (x j : ℝ)| ≤ (N : ℝ) * (maxSubdet (S A) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hj
      push_cast at this
      exact this
    rw [abs_sub_comm]
    refine hj'.trans ?_
    exact mul_le_mul_of_nonneg_left (maxSubdet_S_le A Δ hA) (Nat.cast_nonneg _)
end FourBlockIP.Cor8Aux
end
open Matrix in
theorem solution {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (l u : Fin N → ℤ) (c : Fin N → ℚ)
    (y : Fin N → ℚ)
    (hy : (∀ i, ∑ j, (A i j : ℚ) * y j = b i) ∧ ∀ j, (l j : ℚ) ≤ y j ∧ y j ≤ u j)
    (hyopt : ∀ y' : Fin N → ℚ, (∀ i, ∑ j, (A i j : ℚ) * y' j = b i) →
      (∀ j, (l j : ℚ) ≤ y' j ∧ y' j ≤ u j) → ∑ j, c j * y j ≤ ∑ j, c j * y' j)
    (hfeas : ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ ∀ j, l j ≤ x j ∧ x j ≤ u j) :
    ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ x' : Fin N → ℤ, (∀ i, ∑ j, A i j * x' j = b i) → (∀ j, l j ≤ x' j ∧ x' j ≤ u j) →
        ∑ j, c j * (x j : ℚ) ≤ ∑ j, c j * (x' j : ℚ)) ∧
      ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ (N : ℝ) * (Real.sqrt N * (max Δ 1 : ℕ)) ^ N :=
  FourBlockIP.Cor8Aux.main A Δ hA b l u c y hy hyopt hfeas
