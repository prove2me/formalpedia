-- Prove2me | solution 1 for MinVolEllipsoid.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:13:02.863523+00:00
-- url     : https://prove2.me/submissions/476d40ae-6e7a-4fda-a10b-ef04d7087311

import Mathlib
import Definitions.hex_6e.hex_f5.Def_ConvexOptimization_ellipsoidBody
import Definitions.hex_6b.hex_a8.Def_MinVolEllipsoid_borderedMatrix
import Definitions.hex_61.hex_7a.Def_MinVolEllipsoid_ineq3Right
import Definitions.hex_9a.hex_96.Def_MinVolEllipsoid_Supplement_calS
import Definitions.hex_d5.hex_4f.Def_MinVolEllipsoid_Supplement_quadSet
import Definitions.hex_7a.hex_00.Def_MinVolEllipsoid_Supplement_Jmat
import Definitions.hex_11.hex_32.Def_MinVolEllipsoid_Supplement_Mmat

open Matrix

open MinVolEllipsoid
open MinVolEllipsoid.Supplement

/-- **Theorem 4** (Mittal & Hanasusanto, arXiv:1807.07507v4, Theorem 4, displays (16)–(17), p.15).

Let `𝒫 = {x ∈ ℝᴷ : Sx ≤ t, ‖Q_i x + q_i‖² ≤ 1 ∀ i ∈ [I]}` (16) with `S ∈ ℝ^{J×K}`, `t ∈ ℝᴶ`,
`Q_i ∈ 𝕊ᴷ`, `q_i ∈ ℝᴷ`. Consider any `A ∈ 𝕊ᴷ₊₊` and `b ∈ ℝᴷ`. Then the ellipsoid `ℰ(A, b)` contains
`𝒫` if there exist `N ∈ ℝ^{J×J}_+`, `F ∈ 𝕊ᴷ`, `g ∈ ℝᴷ`, `h ∈ ℝ`, `λ_i ≥ 0`, `α_ij ∈ ℝᴷ`,
`κ_ij ∈ ℝ` such that

`‖α_ij‖ ≤ κ_ij ∀ i, j`,
`[F g; g⊤ h − 1] ⪯ −𝒮⊤N𝒮 + ∑_{i∈[I]} λ_i J_i − ∑_{i∈[I], j∈[J]} M_ij(α_ij, κ_ij)`,
`[F g A; g⊤ h b⊤; A b 𝕀] ⪰ 0`,   (17)

with `𝒮 = [−S t]`, `J_i` and `M_ij(α, κ)` as on p.15.

**Formalization Note** `I` is `Fin p` (possibly empty), `J` is `Fin m`, the dimension is `n`.
`λ` is written `lam`. `‖α‖` is the Euclidean norm `√(α ⬝ᵥ α)`. `P ⪯ Q` is `(Q - P).PosSemidef`
(p.5; Mathlib's `PosSemidef` includes symmetry). `𝒮` is `calS S t`, `J_i` is `Jmat (Q i) (q i)`,
`M_ij(α, κ)` is `Mmat (S j) (t j) (Q i) (q i) α κ`. Assumption 1 is not stated, as on the page. -/
theorem solution {n m p : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (Q : Fin p → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ i, (Q i).IsSymm) (q : Fin p → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (b : Fin n → ℝ)
    (hcert : ∃ (N : Matrix (Fin m) (Fin m) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
      (h : ℝ) (lam : Fin p → ℝ) (α : Fin p → Fin m → Fin n → ℝ) (κ : Fin p → Fin m → ℝ),
      (∀ j j', 0 ≤ N j j') ∧ F.IsSymm ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ i j, Real.sqrt (α i j ⬝ᵥ α i j) ≤ κ i j) ∧
      ((-((calS S t)ᵀ * N * calS S t) + ∑ i, lam i • Jmat (Q i) (q i) -
          ∑ i, ∑ j, Mmat (S j) (t j) (Q i) (q i) (α i j) (κ i j)) -
        MinVolEllipsoid.borderedMatrix F g g (h - 1)).PosSemidef ∧
      (MinVolEllipsoid.ineq3Right A b F g h).PosSemidef) :
    quadSet S t Q q ⊆ ConvexOptimization.ellipsoidBody A b := by
      obtain ⟨N, F, g, h, lam, α, κ, hN, hF, hlam, hακ, hP1, hP2⟩ := hcert
      intro x hx
      obtain ⟨hSx, hQx⟩ := hx
      show (A *ᵥ x + b) ⬝ᵥ (A *ᵥ x + b) ≤ 1
      have hAs : Aᵀ = A := hA.1
      set y : Fin n ⊕ Unit → ℝ := Sum.elim x (fun _ => 1) with hy
      have hSy : calS S t *ᵥ y = t - S *ᵥ x := by
        funext j
        simp [calS, y, mulVec, dotProduct, Fintype.sum_sum_type]
        ring
      have hv : 0 ≤ calS S t *ᵥ y := by
        rw [hSy]; intro j; have := hSx j; simp only [Pi.sub_apply, Pi.zero_apply]; linarith
      have key1 : y ⬝ᵥ (((calS S t)ᵀ * N * calS S t) *ᵥ y)
          = (calS S t *ᵥ y) ⬝ᵥ (N *ᵥ (calS S t *ᵥ y)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      have hNnn : 0 ≤ (calS S t *ᵥ y) ⬝ᵥ (N *ᵥ (calS S t *ᵥ y)) := by
        apply Finset.sum_nonneg
        intro i _
        apply mul_nonneg (hv i)
        simp only [mulVec, dotProduct]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hN i j) (hv j)
      have hBq : ∀ (F' : Matrix (Fin n) (Fin n) ℝ) (c r : Fin n → ℝ) (d : ℝ),
          y ⬝ᵥ (MinVolEllipsoid.borderedMatrix F' c r d *ᵥ y)
          = x ⬝ᵥ (F' *ᵥ x) + c ⬝ᵥ x + r ⬝ᵥ x + d := by
        intro F' c r d
        simp [MinVolEllipsoid.borderedMatrix, y, dotProduct, mulVec, Fintype.sum_sum_type]
        simp only [mul_add, Finset.sum_add_distrib]
        rw [show ∑ a, x a * c a = ∑ a, c a * x a from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        ring
      have hB : ∀ c : ℝ, y ⬝ᵥ (MinVolEllipsoid.borderedMatrix F g g c *ᵥ y)
          = x ⬝ᵥ (F *ᵥ x) + 2 * (g ⬝ᵥ x) + c := by
        intro c; rw [hBq]; ring
      have hJ : ∀ i, y ⬝ᵥ (Jmat (Q i) (q i) *ᵥ y) ≤ 0 := by
        intro i
        have hQs : (Q i)ᵀ = Q i := hQ i
        have e : y ⬝ᵥ (Jmat (Q i) (q i) *ᵥ y)
            = (Q i *ᵥ x + q i) ⬝ᵥ (Q i *ᵥ x + q i) - 1 := by
          have e1 : q i ᵥ* Q i = Q i *ᵥ q i := by rw [← mulVec_transpose, hQs]
          have e2 : x ⬝ᵥ (Q i *ᵥ q i) = (Q i *ᵥ x) ⬝ᵥ q i := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hQs]
          rw [Jmat, hBq, hQs, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQs, e1,
            dotProduct_comm (Q i *ᵥ q i) x, e2]
          simp only [dotProduct_add, add_dotProduct]
          rw [dotProduct_comm (q i) (Q i *ᵥ x)]
          ring
        have := hQx i
        linarith
      have hCS : ∀ (a v : Fin n → ℝ), v ⬝ᵥ v ≤ 1 → -Real.sqrt (a ⬝ᵥ a) ≤ a ⬝ᵥ v := by
        intro a v hvv
        have hq : 0 ≤ (a - (a ⬝ᵥ v) • v) ⬝ᵥ (a - (a ⬝ᵥ v) • v) :=
          Finset.sum_nonneg fun k _ => mul_self_nonneg _
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          at hq
        rw [dotProduct_comm v a] at hq
        have hsq : (a ⬝ᵥ v) ^ 2 ≤ a ⬝ᵥ a := by nlinarith [sq_nonneg (a ⬝ᵥ v)]
        have := Real.abs_le_sqrt hsq
        have := neg_abs_le (a ⬝ᵥ v)
        linarith
      have hM : ∀ i j, 0 ≤ y ⬝ᵥ (Mmat (S j) (t j) (Q i) (q i) (α i j) (κ i j) *ᵥ y) := by
        intro i j
        have hQs : (Q i)ᵀ = Q i := hQ i
        have e : y ⬝ᵥ (Mmat (S j) (t j) (Q i) (q i) (α i j) (κ i j) *ᵥ y)
            = (t j - (S *ᵥ x) j) * (α i j ⬝ᵥ (Q i *ᵥ x + q i) + κ i j) := by
          have hvv : ∀ u v : Fin n → ℝ, x ⬝ᵥ (vecMulVec u v *ᵥ x) = (x ⬝ᵥ u) * (v ⬝ᵥ x) := by
            intro u v
            simp only [dotProduct, mulVec, vecMulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
            ring
          have hSj : (S *ᵥ x) j = S j ⬝ᵥ x := rfl
          have f1 : (α i j ᵥ* Q i) ⬝ᵥ x = α i j ⬝ᵥ (Q i *ᵥ x) := (dotProduct_mulVec _ _ _).symm
          have f2 : x ⬝ᵥ (Q i *ᵥ α i j) = α i j ⬝ᵥ (Q i *ᵥ x) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hQs, dotProduct_comm]
          have f3 : (Q i *ᵥ α i j) ⬝ᵥ x = α i j ⬝ᵥ (Q i *ᵥ x) := by rw [dotProduct_comm, f2]
          rw [Mmat, hBq]
          simp only [neg_mulVec, smul_mulVec, add_mulVec, dotProduct_neg, dotProduct_smul,
            dotProduct_add, hvv, smul_dotProduct, sub_dotProduct, smul_eq_mul, f1, f2, f3, hSj]
          rw [dotProduct_comm x (S j)]
          ring
        rw [e]
        apply mul_nonneg
        · have := hSx j; linarith
        · have := hCS (α i j) _ (hQx i)
          have := hακ i j
          linarith
      have h1 := hP1.dotProduct_mulVec_nonneg y
      simp only [star_trivial, sub_mulVec, add_mulVec, neg_mulVec, dotProduct_sub, dotProduct_add,
        dotProduct_neg, key1, hB, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
        smul_eq_mul] at h1
      have hs1 : ∑ i, lam i * (y ⬝ᵥ (Jmat (Q i) (q i) *ᵥ y)) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hJ i)
      have hs2 : 0 ≤ ∑ i, ∑ j, y ⬝ᵥ (Mmat (S j) (t j) (Q i) (q i) (α i j) (κ i j) *ᵥ y) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j
      set u : Fin n → ℝ := -(A *ᵥ x + b) with hu
      set w : (Fin n ⊕ Unit) ⊕ Fin n → ℝ := Sum.elim y u with hw
      have hD : MinVolEllipsoid.stackAb A b *ᵥ y = A *ᵥ x + b := by
        funext i
        simp [MinVolEllipsoid.stackAb, y, mulVec, dotProduct, Fintype.sum_sum_type]
      have hC : (Matrix.of fun i j => Sum.elim (fun k => A k j) (fun _ => b j) i :
          Matrix (Fin n ⊕ Unit) (Fin n) ℝ) = (MinVolEllipsoid.stackAb A b)ᵀ := by
        ext i j
        rcases i with k | k
        · simp [MinVolEllipsoid.stackAb]
          exact congrFun (congrFun hAs.symm k) j
        · simp [MinVolEllipsoid.stackAb]
      have h2 := hP2.dotProduct_mulVec_nonneg w
      simp only [star_trivial, MinVolEllipsoid.ineq3Right, hC, hw, fromBlocks_mulVec,
        sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, hB, one_mulVec,
        dotProduct_add, mulVec_transpose, hD] at h2
      rw [dotProduct_comm y (u ᵥ* _), ← dotProduct_mulVec, hD] at h2
      rw [show u ⬝ᵥ A *ᵥ x + u ⬝ᵥ b = u ⬝ᵥ (A *ᵥ x + b) from (dotProduct_add _ _ _).symm] at h2
      simp only [hu, dotProduct_neg, neg_dotProduct, neg_neg] at h2
      linarith
