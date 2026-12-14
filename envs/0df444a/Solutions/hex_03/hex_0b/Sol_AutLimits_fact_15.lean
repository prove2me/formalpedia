-- Prove2me | solution 1 for AutLimits.fact_15
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:35:35.447303+00:00
-- url     : https://prove2.me/submissions/ecddf736-e725-4c80-a51a-fe351ed7ac82

import Mathlib
import Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_030beab3

/-- An element of `Sp` whose upper-right block vanishes lies in `P`. -/
lemma mem_P_of_blk {k : ℕ} (g : Sp (Fin k))
    (hg : ∀ i j, (g : BMat (Fin k)) (Sum.inl i) (Sum.inr j) = 0) : g ∈ P (Fin k) := by
  have hsub : g • Zlag (Fin k) ⊆ Zlag (Fin k) := by
    rintro _ ⟨v, hv, rfl⟩ i
    show (toBMat g *ᵥ v) (Sum.inl i) = 0
    have h1 : ∀ j, v (Sum.inl j) = 0 := hv
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, h1, mul_zero,
      Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [show toBMat g (Sum.inl i) (Sum.inr j) = 0 from hg i j, zero_mul]
  show g ∈ MulAction.stabilizer (Sp (Fin k)) (Zlag (Fin k))
  rw [MulAction.mem_stabilizer_iff]
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set]) (Set.toFinite _)

lemma P_ne_top {k : ℕ} (hk : 1 ≤ k) : P (Fin k) ≠ ⊤ := by
  intro h
  have hJ : SymplecticGroup.symJ (Fin k) (ZMod 2) ∈ P (Fin k) := h ▸ Subgroup.mem_top _
  have hJ' : SymplecticGroup.symJ (Fin k) (ZMod 2) • Zlag (Fin k) = Zlag (Fin k) := hJ
  let i0 : Fin k := ⟨0, hk⟩
  let v : BVec (Fin k) := Pi.single (Sum.inr i0) 1
  have hv : v ∈ Zlag (Fin k) := by
    intro i
    simp [v]
  have hmem : SymplecticGroup.symJ (Fin k) (ZMod 2) • v ∈ Zlag (Fin k) := by
    rw [← hJ']
    exact Set.smul_mem_smul_set hv
  have := hmem i0
  change (Matrix.J (Fin k) (ZMod 2) *ᵥ v) (Sum.inl i0) = 0 at this
  simp [v, Matrix.J, mulVec_single] at this

lemma card_Sp_le (k : ℕ) : Nat.card (Sp (Fin k)) ≤ Nat.card (GL (Fin k ⊕ Fin k) (ZMod 2)) := by
  let f : Sp (Fin k) → GL (Fin k ⊕ Fin k) (ZMod 2) := fun g =>
    ⟨toBMat g, toBMat g⁻¹, congrArg Subtype.val (mul_inv_cancel g),
      congrArg Subtype.val (inv_mul_cancel g)⟩
  apply Nat.card_le_card_of_injective f
  intro g h hgh
  apply Subtype.ext
  exact congrArg Units.val hgh

lemma card_GL_sum (k : ℕ) :
    Nat.card (GL (Fin k ⊕ Fin k) (ZMod 2)) = Nat.card (GL (Fin (k + k)) (ZMod 2)) :=
  Nat.card_congr
    (Units.mapEquiv (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) finSumFinEquiv).toMulEquiv).toEquiv

lemma card_GL_two (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod 2)) = ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

/-- The symmetric matrix attached to a function on unordered pairs. -/
def symOf {k : ℕ} (f : Sym2 (Fin k) → ZMod 2) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => f s(i, j)

lemma symOf_transpose {k : ℕ} (f : Sym2 (Fin k) → ZMod 2) : (symOf f)ᵀ = symOf f := by
  ext i j
  simp [symOf, Sym2.eq_swap]

lemma symOf_inj {k : ℕ} : Function.Injective (symOf (k := k)) := by
  intro f g h
  funext s
  induction s using Sym2.ind with
  | h i j => exact congrFun (congrFun h i) j

/-- The Siegel parabolic element `[[A, 0], [S A, A⁻ᵀ]]`. -/
def pMat {k : ℕ} (A : GL (Fin k) (ZMod 2)) (S : Matrix (Fin k) (Fin k) (ZMod 2)) : BMat (Fin k) :=
  Matrix.fromBlocks (A : Matrix (Fin k) (Fin k) (ZMod 2)) 0 (S * A)
    ((↑A⁻¹ : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ)

lemma pMat_mem {k : ℕ} (A : GL (Fin k) (ZMod 2)) (S : Matrix (Fin k) (Fin k) (ZMod 2))
    (hS : Sᵀ = S) : pMat A S ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [pMat, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hS, Matrix.mul_assoc]
  · simp
  · rw [Matrix.mul_zero, sub_zero, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- The injection `GL(k) × Sym(k) → P(2k)`. -/
def toP {k : ℕ} (x : GL (Fin k) (ZMod 2) × (Sym2 (Fin k) → ZMod 2)) : P (Fin k) :=
  ⟨⟨pMat x.1 (symOf x.2), pMat_mem _ _ (symOf_transpose _)⟩,
    mem_P_of_blk _ (fun i j => by simp [pMat])⟩

lemma toP_inj {k : ℕ} : Function.Injective (toP (k := k)) := by
  rintro ⟨A, f⟩ ⟨A', f'⟩ h
  have h1 : pMat A (symOf f) = pMat A' (symOf f') := congrArg (fun x => x.1.1) h
  rw [pMat, pMat, Matrix.fromBlocks_inj] at h1
  obtain ⟨hA, -, hS, -⟩ := h1
  have hA' : A = A' := Units.ext hA
  subst hA'
  have hS' : symOf f = symOf f' := by
    have := congrArg (fun X => X * (↑A⁻¹ : Matrix (Fin k) (Fin k) (ZMod 2))) hS
    simpa [Matrix.mul_assoc] using this
  rw [symOf_inj hS']

lemma card_P_ge (k : ℕ) :
    Nat.card (GL (Fin k) (ZMod 2)) * 2 ^ (Nat.choose (k + 1) 2) ≤ Nat.card (P (Fin k)) := by
  have := Nat.card_le_card_of_injective _ (toP_inj (k := k))
  rw [Nat.card_prod, Nat.card_fun] at this
  simpa [Nat.card_eq_fintype_card, Sym2.card, ZMod.card] using this

lemma numeric (k : ℕ) (hk : 1 ≤ k) :
    (∏ i : Fin (k + k), (2 ^ (k + k) - 2 ^ (i : ℕ))) ≤
      ((∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ))) * 2 ^ (Nat.choose (k + 1) 2)) ^ 3 := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num
  · have hc : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      have : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' this
    have hlow : (2 ^ (k - 1)) ^ k ≤ ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
      calc (2 ^ (k - 1)) ^ k = ∏ _i : Fin k, 2 ^ (k - 1) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod' (fun i _ => ?_)
          have h1 : 2 ^ (i : ℕ) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
    calc (∏ i : Fin (k + k), (2 ^ (k + k) - 2 ^ (i : ℕ))) ≤ ∏ _i : Fin (k + k), 2 ^ (k + k) :=
          Finset.prod_le_prod' (fun i _ => Nat.sub_le _ _)
      _ = 2 ^ ((k + k) * (k + k)) := by simp [← pow_mul]
      _ ≤ 2 ^ (3 * ((k - 1) * k + Nat.choose (k + 1) 2)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at *
          nlinarith
      _ = ((2 ^ (k - 1)) ^ k * 2 ^ Nat.choose (k + 1) 2) ^ 3 := by
          rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm 3]
      _ ≤ _ := by
          gcongr

end P2M_030beab3

open P2M_030beab3

theorem solution (k : ℕ) (hk : 1 ≤ k) : IsLarge (P (Fin k)) := by
  refine ⟨P_ne_top hk, ?_⟩
  calc Nat.card (Sp (Fin k)) ≤ Nat.card (GL (Fin k ⊕ Fin k) (ZMod 2)) := card_Sp_le k
    _ = ∏ i : Fin (k + k), (2 ^ (k + k) - 2 ^ (i : ℕ)) := by rw [card_GL_sum, card_GL_two]
    _ ≤ ((∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ))) * 2 ^ (Nat.choose (k + 1) 2)) ^ 3 := numeric k hk
    _ ≤ Nat.card (P (Fin k)) ^ 3 := by
        rw [← card_GL_two]
        exact Nat.pow_le_pow_left (card_P_ge k) 3
