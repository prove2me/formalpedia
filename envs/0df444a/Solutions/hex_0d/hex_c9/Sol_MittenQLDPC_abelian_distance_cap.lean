-- Prove2me | solution 1 for MittenQLDPC.abelian_distance_cap
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:32:39.708014+00:00
-- url     : https://prove2.me/submissions/716fce01-b6ea-4cbc-a706-c920212cc465

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_0dc9b9b6

lemma add_self {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

variable {G : Type*} [Group G]

lemma coeff_mul_eq_sum [Fintype G] (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

variable {m n p : Type*} [DecidableEq p]

lemma matL_kron_one (A : Matrix m n (GA G)) (i : m) (j : p) (y : G) (k : n) (l : p) (g : G) :
    matL (A ⊗ₖ (1 : Matrix p p (GA G))) ((i, j), y) ((k, l), g) =
      if j = l then (A i k).coeff (y * g⁻¹) else 0 := by
  simp only [matL, kronecker_apply, one_apply, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

lemma matR_one_kron (B : Matrix m n (GA G)) (i : p) (j : m) (y : G) (k : p) (l : n) (g : G) :
    matR ((1 : Matrix p p (GA G)) ⊗ₖ B) ((i, j), y) ((k, l), g) =
      if i = k then (B j l).coeff (y⁻¹ * g) else 0 := by
  simp only [matR, kronecker_apply, one_apply, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

lemma matL_kron_mulVec [Fintype G] [Fintype n] [Fintype p] (A : Matrix m n (GA G))
    (V : Matrix n p (GA G)) :
    matL (A ⊗ₖ (1 : Matrix p p (GA G))) *ᵥ (fun q : (n × p) × G => (V q.1.1 q.1.2).coeff q.2) =
      fun q : (m × p) × G => ((A * V) q.1.1 q.1.2).coeff q.2 := by
  funext ⟨⟨i, l⟩, y⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, matL_kron_one, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Matrix.mul_apply]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [coeff_mul_eq_sum]

lemma wt_eq_sum [Fintype G] (a : GA G) : wt a = ∑ y, if a.coeff y ≠ 0 then 1 else 0 := by
  classical
  unfold wt
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp

lemma mem_rowSpace_iff {r c : Type*} [Fintype r] (H : Matrix r c (ZMod 2)) (v : c → ZMod 2) :
    v ∈ rowSpace H ↔ ∃ w, w ᵥ* H = v := by
  unfold rowSpace
  have : Submodule.span (ZMod 2) (Set.range H) = LinearMap.range H.vecMulLinear := by
    rw [_root_.range_vecMulLinear]; rfl
  rw [this, LinearMap.mem_range]
  rfl

end P2M_0dc9b9b6

theorem solution {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenForm a₀ a₁ b₀ b₁) :
    row2 a₀ a₁ *ᵥ ![a₁, a₀] = 0 ∧
    IsZLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
      (mittenVec (toVec a₁) 0 (toVec a₀) 0 0) ∧
    lpD (row2 a₀ a₁) (row2 b₀ b₁) ≤ ((wt a₀ + wt a₁ : ℕ) : ℕ∞) := by
  have hcomm : a₀ * a₁ = a₁ * a₀ := mul_comm a₀ a₁
  have part1 : row2 a₀ a₁ *ᵥ ![a₁, a₀] = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, row2, hcomm, P2M_0dc9b9b6.add_self]
  set z := mittenVec (toVec a₁) 0 (toVec a₀) 0 0 with hz
  -- the `D`-block matrix of `z`
  let V : Matrix (Fin 2) (Fin 2) (GA G) := !![a₁, 0; a₀, 0]
  have hzl : z ∘ Sum.inl = fun q : (Fin 2 × Fin 2) × G => (V q.1.1 q.1.2).coeff q.2 := by
    funext ⟨⟨i, j⟩, t⟩
    fin_cases i <;> fin_cases j <;> simp [hz, mittenVec, toVec, V]
  have hzr : z ∘ Sum.inr = 0 := by
    funext ⟨⟨i, j⟩, t⟩
    simp [hz, mittenVec]
  have hAV : row2 a₀ a₁ * V = 0 := by
    ext i j
    fin_cases i; fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, row2, V, hcomm, P2M_0dc9b9b6.add_self]
  have hX : lpHX (row2 a₀ a₁) (row2 b₀ b₁) *ᵥ z = 0 := by
    unfold lpHX
    rw [fromCols_mulVec, hzl, hzr, P2M_0dc9b9b6.matL_kron_mulVec, hAV, mulVec_zero, add_zero]
    funext q
    simp
  have hnot : z ∉ rowSpace (lpHZ (row2 a₀ a₁) (row2 b₀ b₁)) := by
    intro hmem
    rw [P2M_0dc9b9b6.mem_rowSpace_iff] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨⟨g₁, g₂, g₃, g₄, g₅, -, ha₁⟩, -, -, hRb⟩ := h
    set w₀ : G → ZMod 2 := fun y => w (((0 : Fin 2), (0 : Fin 1)), y) with hw₀def
    have key : ∀ (l' : Fin 2) (x : G),
        (w ᵥ* lpHZ (row2 a₀ a₁) (row2 b₀ b₁)) (Sum.inl (((0 : Fin 2), l'), x)) =
          ∑ y, w₀ y * (![b₀, b₁] l').coeff (y⁻¹ * x) := by
      intro l' x
      unfold lpHZ
      rw [vecMul_fromCols]
      simp only [Sum.elim_inl, vecMul, dotProduct, Fintype.sum_prod_type,
        P2M_0dc9b9b6.matR_one_kron, mul_ite, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Fin.sum_univ_two, Fin.sum_univ_one, hw₀def]
      simp [row2]
    have h01 : w₀ ᵥ* Rrep b₁ = 0 := by
      funext x
      have := congrFun hw (Sum.inl (((0 : Fin 2), (1 : Fin 2)), x))
      rw [key] at this
      simpa [hz, mittenVec, vecMul, dotProduct, Rrep] using this
    have hw₀ : w₀ = 0 := by
      apply Matrix.vecMul_injective_of_isUnit hRb
      show w₀ ᵥ* Rrep b₁ = 0 ᵥ* Rrep b₁
      rw [h01, zero_vecMul]
    have h00 : a₁.coeff 1 = 0 := by
      have := congrFun hw (Sum.inl (((0 : Fin 2), (0 : Fin 2)), 1))
      rw [key, hw₀] at this
      simpa [hz, mittenVec, toVec] using this.symm
    rw [ha₁.1] at h00
    simp [ha₁.2.1, ha₁.2.2.1] at h00
  have hZL : IsZLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁)) z :=
    ⟨hX, hnot⟩
  have hham : hammingNorm z = wt a₀ + wt a₁ := by
    unfold hammingNorm
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, hz, mittenVec, toVec, P2M_0dc9b9b6.wt_eq_sum]
    exact add_comm _ _
  refine ⟨part1, hZL, ?_⟩
  unfold lpD cssDistance
  refine le_trans (min_le_right _ _) ?_
  unfold zDistance
  refine le_trans (iInf₂_le z hZL) ?_
  rw [hham]
