-- Prove2me | solution 1 for RobustPCA.Recovery.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:25.280535+00:00
-- url     : https://prove2.me/submissions/25be3b0e-7261-4939-b26d-d7593adb7873

import Definitions.hex_f4.hex_4d.Def_RobustPCA_Recovery_Setup
open MatrixCompletion
open RobustPCA.Recovery

/-!
Equation (2.2): `‖𝒫_T (e_i e_jᵀ)‖_F ≤ √(2μr/n)`.

Write `p = U Uᵀ e_i` and `q = V Vᵀ e_j`, i.e. `p a = ∑ k, u k a * u k i` and
`q b = ∑ k, v k b * v k j`.  Then `𝒫_T (e_i e_jᵀ) = p e_jᵀ + (e_i - p) qᵀ`, and since `p` is
orthogonal to `e_i - p` the squared Frobenius norm is `P + (1 - P) Q` with
`P = ∑ k, (u k i) ^ 2` and `Q = ∑ k, (v k j) ^ 2`.  Both `P` and `Q` are nonnegative and at most
`μ r / n`, so the squared norm is at most `2 μ r / n`.
-/

namespace RobustPCAEq22

/-- For an orthonormal family `u`, the `i`-th column `a ↦ ∑ k, u k a * u k i` of the projector
`U Uᵀ` has squared Euclidean norm `∑ k, (u k i) ^ 2`. -/
private lemma sum_sq_proj {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : ∀ k l, ∑ a, u k a * u l a = if k = l then 1 else 0) (i : Fin n) :
    ∑ a, (∑ k, u k a * u k i) ^ 2 = ∑ k, (u k i) ^ 2 := by
  have h1 : ∀ a, (∑ k, u k a * u k i) ^ 2
      = ∑ k, ∑ l, (u k i * u l i) * (u k a * u l a) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h2 : ∀ k l, ∑ a, (u k i * u l i) * (u k a * u l a)
      = (u k i * u l i) * (if k = l then 1 else 0) := by
    intro k l
    rw [← Finset.mul_sum, hu k l]
  have h3 : ∀ k, ∑ l, (u k i * u l i) * (if k = l then (1 : ℝ) else 0) = (u k i) ^ 2 := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, mul_one, sq]
    · intro l _ hl
      rw [if_neg (Ne.symm hl), mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  calc ∑ a, (∑ k, u k a * u k i) ^ 2
      = ∑ a, ∑ k, ∑ l, (u k i * u l i) * (u k a * u l a) :=
        Finset.sum_congr rfl (fun a _ => h1 a)
    _ = ∑ k, ∑ a, ∑ l, (u k i * u l i) * (u k a * u l a) := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ a, (u k i * u l i) * (u k a * u l a) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ k, ∑ l, (u k i * u l i) * (if k = l then 1 else 0) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => h2 k l))
    _ = ∑ k, (u k i) ^ 2 := Finset.sum_congr rfl (fun k _ => h3 k)

/-- The coordinate vector `e_i` has unit norm. -/
private lemma sum_delta_sq {n : ℕ} (i : Fin n) :
    ∑ a : Fin n, (if a = i then (1 : ℝ) else 0) ^ 2 = 1 := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_pow]
  · intro a _ ha
    rw [if_neg ha]
    exact zero_pow two_ne_zero
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pairing with the coordinate vector `e_i` evaluates at `i`. -/
private lemma sum_delta_mul {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ a : Fin n, (if a = i then (1 : ℝ) else 0) * f a = f i := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro a _ ha
    rw [if_neg ha, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Squared Frobenius norm of the matrix `x zᵀ + y wᵀ`. -/
private lemma sum_sq_rank_two {m n : ℕ} (x y : Fin m → ℝ) (z w : Fin n → ℝ) :
    ∑ a, ∑ b, (x a * z b + y a * w b) ^ 2 =
      (∑ a, x a ^ 2) * (∑ b, z b ^ 2) + 2 * ((∑ a, x a * y a) * (∑ b, z b * w b))
        + (∑ a, y a ^ 2) * (∑ b, w b ^ 2) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The vector `p = U Uᵀ e_i` is orthogonal to `e_i - p`. -/
private lemma sum_proj_mul_compl {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : ∀ k l, ∑ a, u k a * u l a = if k = l then 1 else 0) (i : Fin n) :
    ∑ a, (∑ k, u k a * u k i) * ((if a = i then (1 : ℝ) else 0) - ∑ k, u k a * u k i) = 0 := by
  have h : ∀ a, (∑ k, u k a * u k i) * ((if a = i then (1 : ℝ) else 0) - ∑ k, u k a * u k i)
      = (if a = i then (1 : ℝ) else 0) * (∑ k, u k a * u k i) - (∑ k, u k a * u k i) ^ 2 := by
    intro a
    ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_sub_distrib,
    sum_delta_mul i (fun a => ∑ k, u k a * u k i), sum_sq_proj u hu i,
    Finset.sum_congr rfl (fun k _ => (sq (u k i)).symm)]
  exact sub_self _

/-- The vector `e_i - U Uᵀ e_i` has squared norm `1 - ∑ k, (u k i) ^ 2`. -/
private lemma sum_sq_compl {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : ∀ k l, ∑ a, u k a * u l a = if k = l then 1 else 0) (i : Fin n) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) - ∑ k, u k a * u k i) ^ 2 = 1 - ∑ k, (u k i) ^ 2 := by
  have h : ∀ a, ((if a = i then (1 : ℝ) else 0) - ∑ k, u k a * u k i) ^ 2
      = (if a = i then (1 : ℝ) else 0) ^ 2
        - 2 * ((if a = i then (1 : ℝ) else 0) * (∑ k, u k a * u k i))
        + (∑ k, u k a * u k i) ^ 2 := by
    intro a
    ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_delta_sq i, sum_delta_mul i (fun a => ∑ k, u k a * u k i),
    sum_sq_proj u hu i, Finset.sum_congr rfl (fun k _ => (sq (u k i)).symm)]
  ring

/-- The coordinate matrix `e_i e_jᵀ` as a product of two indicator functions. -/
private lemma coordinateMatrix_apply {n : ℕ} (i j a b : Fin n) :
    coordinateMatrix i j a b
      = (if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) := by
  unfold coordinateMatrix
  by_cases ha : a = i
  · by_cases hb : b = j
    · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb, mul_one]
    · rw [if_neg (fun h => hb h.2), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha h.1), if_neg ha, zero_mul]

/-- `U Uᵀ (e_i e_jᵀ) = p e_jᵀ` with `p = U Uᵀ e_i`. -/
private lemma left_coord_apply {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r)
    (i j a b : Fin n) :
    leftSingularProjection SV (coordinateMatrix i j) a b
      = (∑ k, SV.u k a * SV.u k i) * (if b = j then (1 : ℝ) else 0) := by
  unfold leftSingularProjection
  have h : ∀ a' : Fin n, (∑ k, SV.u k a * SV.u k a') * coordinateMatrix i j a' b
      = (if a' = i then (1 : ℝ) else 0)
        * ((∑ k, SV.u k a * SV.u k a') * (if b = j then (1 : ℝ) else 0)) := by
    intro a'
    rw [coordinateMatrix_apply i j a' b]
    ring
  rw [Finset.sum_congr rfl (fun a' _ => h a'),
    sum_delta_mul i (fun a' => (∑ k, SV.u k a * SV.u k a') * (if b = j then (1 : ℝ) else 0))]

/-- `(e_i e_jᵀ) V Vᵀ = e_i qᵀ` with `q = V Vᵀ e_j`. -/
private lemma right_coord_apply {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r)
    (i j a b : Fin n) :
    rightSingularProjection SV (coordinateMatrix i j) a b
      = (if a = i then (1 : ℝ) else 0) * (∑ k, SV.v k b * SV.v k j) := by
  unfold rightSingularProjection
  have h : ∀ b' : Fin n, coordinateMatrix i j a b' * (∑ k, SV.v k b' * SV.v k b)
      = (if b' = j then (1 : ℝ) else 0)
        * ((if a = i then (1 : ℝ) else 0) * (∑ k, SV.v k b * SV.v k b')) := by
    intro b'
    rw [coordinateMatrix_apply i j a b',
      Finset.sum_congr rfl (fun k _ => mul_comm (SV.v k b') (SV.v k b))]
    ring
  rw [Finset.sum_congr rfl (fun b' _ => h b'),
    sum_delta_mul j (fun b' => (if a = i then (1 : ℝ) else 0) * (∑ k, SV.v k b * SV.v k b'))]

/-- `U Uᵀ (e_i e_jᵀ) V Vᵀ = p qᵀ` with `p = U Uᵀ e_i`, `q = V Vᵀ e_j`. -/
private lemma twoSided_coord_apply {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r)
    (i j a b : Fin n) :
    twoSidedSingularProjection SV (coordinateMatrix i j) a b
      = (∑ k, SV.u k a * SV.u k i) * (∑ k, SV.v k b * SV.v k j) := by
  unfold twoSidedSingularProjection
  have h : ∀ a' b' : Fin n,
      (∑ k, SV.u k a * SV.u k a') * coordinateMatrix i j a' b' * (∑ l, SV.v l b' * SV.v l b)
      = (if b' = j then (1 : ℝ) else 0)
        * ((if a' = i then (1 : ℝ) else 0)
          * ((∑ k, SV.u k a * SV.u k a') * (∑ l, SV.v l b * SV.v l b'))) := by
    intro a' b'
    rw [coordinateMatrix_apply i j a' b',
      Finset.sum_congr rfl (fun l _ => mul_comm (SV.v l b') (SV.v l b))]
    ring
  have h' : ∀ a' : Fin n,
      ∑ b', (∑ k, SV.u k a * SV.u k a') * coordinateMatrix i j a' b'
        * (∑ l, SV.v l b' * SV.v l b)
      = (if a' = i then (1 : ℝ) else 0)
          * ((∑ k, SV.u k a * SV.u k a') * (∑ l, SV.v l b * SV.v l j)) := by
    intro a'
    rw [Finset.sum_congr rfl (fun b' _ => h a' b'),
      sum_delta_mul j (fun b' => (if a' = i then (1 : ℝ) else 0)
        * ((∑ k, SV.u k a * SV.u k a') * (∑ l, SV.v l b * SV.v l b')))]
  rw [Finset.sum_congr rfl (fun a' _ => h' a'),
    sum_delta_mul i (fun a' => (∑ k, SV.u k a * SV.u k a') * (∑ l, SV.v l b * SV.v l j))]

/-- Entries of `𝒫_T (e_i e_jᵀ)`: it is `p e_jᵀ + (e_i - p) qᵀ` with `p = U Uᵀ e_i`,
`q = V Vᵀ e_j`. -/
private lemma tangent_coord_apply {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r)
    (i j a b : Fin n) :
    tangentProjection SV (coordinateMatrix i j) a b
      = (∑ k, SV.u k a * SV.u k i) * (if b = j then (1 : ℝ) else 0)
        + ((if a = i then (1 : ℝ) else 0) - ∑ k, SV.u k a * SV.u k i)
          * (∑ k, SV.v k b * SV.v k j) := by
  have hT : tangentProjection SV (coordinateMatrix i j) a b
      = leftSingularProjection SV (coordinateMatrix i j) a b
        + rightSingularProjection SV (coordinateMatrix i j) a b
        - twoSidedSingularProjection SV (coordinateMatrix i j) a b := rfl
  rw [hT, left_coord_apply SV i j a b, right_coord_apply SV i j a b,
    twoSided_coord_apply SV i j a b]
  ring

/-- `‖𝒫_T (e_i e_jᵀ)‖_F² = P + (1 - P) Q` with `P = ∑ k, (u k i) ^ 2`, `Q = ∑ k, (v k j) ^ 2`. -/
private lemma frobeniusNormSq_tangent_coord {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r)
    (i j : Fin n) :
    frobeniusNormSq (tangentProjection SV (coordinateMatrix i j))
      = (∑ k, (SV.u k i) ^ 2) + (1 - ∑ k, (SV.u k i) ^ 2) * (∑ k, (SV.v k j) ^ 2) := by
  unfold frobeniusNormSq
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
    (fun b _ => congrArg (fun t => t ^ 2) (tangent_coord_apply SV i j a b)))]
  rw [sum_sq_rank_two, sum_sq_proj SV.u SV.u_orthonormal i, sum_delta_sq j,
    sum_proj_mul_compl SV.u SV.u_orthonormal i, sum_sq_compl SV.u SV.u_orthonormal i,
    sum_sq_proj SV.v SV.v_orthonormal j]
  ring

end RobustPCAEq22

theorem solution {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (μ : ℝ)
    (hinc : Incoherent SV μ) (hμr : μ * r ≤ n) (i j : Fin n) :
    frobeniusNorm (tangentProjection SV (coordinateMatrix i j)) ≤
      Real.sqrt (2 * μ * r / n) := by
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  rw [RobustPCAEq22.frobeniusNormSq_tangent_coord SV i j]
  have hP0 : 0 ≤ ∑ k, (SV.u k i) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hQ0 : 0 ≤ ∑ k, (SV.v k j) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hP : ∑ k, (SV.u k i) ^ 2 ≤ μ * r / n := hinc.1 i
  have hQ : ∑ k, (SV.v k j) ^ 2 ≤ μ * r / n := hinc.2.1 j
  have hPQ : 0 ≤ (∑ k, (SV.u k i) ^ 2) * (∑ k, (SV.v k j) ^ 2) := mul_nonneg hP0 hQ0
  have h2 : 2 * μ * r / n = 2 * (μ * r / n) := by ring
  rw [h2]
  linarith
