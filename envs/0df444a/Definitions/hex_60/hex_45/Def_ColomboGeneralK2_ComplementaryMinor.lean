-- Prove2me | Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
-- name    : ColomboGeneralK2_ComplementaryMinor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:21:20.872253+00:00
-- url     : https://prove2.me/theorems/6045c006-2c8a-5665-a0ce-88aaf872d589
-- title:
--   Complementary Minor
-- statement:
--   Definitions and structural lemmas for Complementary Minor, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


set_option autoImplicit true
namespace ColomboGeneralK2
def pairBlockPerm {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 ↦ σ)
@[simp]
theorem pairBlockPerm_apply {n : Nat} (σ : Equiv.Perm (Fin n))
    (q : Fin n) (side : Fin 2) :
    pairBlockPerm σ (q, side) = (σ q, side) := by
  rfl
@[simp]
theorem pairBlockPerm_sign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (pairBlockPerm σ) = 1 := by
  rw [pairBlockPerm, Equiv.Perm.sign_prodCongrLeft]
  simp
def normalizedTop {R ι κ : Type*} [Zero R] [One R] [Neg R]
    [DecidableEq ι] [DecidableEq κ] (C : Matrix κ ι R) :
    Matrix ι (ι ⊕ κ) R :=
  Matrix.fromCols 1 (-C.transpose)
def normalizedKernel {R ι κ : Type*} [Zero R] [One R]
    [DecidableEq κ] (C : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R :=
  Matrix.fromCols C 1
def complementSelector {R ι κ : Type*} [Zero R] [One R]
    [DecidableEq ι] [DecidableEq κ]
    (e : Equiv.Perm (ι ⊕ κ)) : Matrix κ (ι ⊕ κ) R :=
  (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) R).submatrix (e ∘ Sum.inr) id
def completionMatrix {R ι κ : Type*} [Zero R] [One R] [Neg R]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromRows (normalizedTop C) (complementSelector e)
def normalizedShear {R ι κ : Type*} [Zero R] [One R]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 1 C.transpose 0 1
def pairBlockPermOf {α : Type*} (σ : Equiv.Perm α) :
    Equiv.Perm (α × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 ↦ σ)
@[simp]
theorem pairBlockPermOf_apply {α : Type*} (σ : Equiv.Perm α)
    (q : α) (side : Fin 2) :
    pairBlockPermOf σ (q, side) = (σ q, side) := by
  rfl
@[simp]
theorem pairBlockPermOf_sign {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Equiv.Perm.sign (pairBlockPermOf σ) = 1 := by
  rw [pairBlockPermOf, Equiv.Perm.sign_prodCongrLeft]
  simp
def extendLast {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquivLast (n := n)).symm).permCongr σ.optionCongr
@[simp]
theorem extendLast_castSucc {n : Nat} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLast σ i.castSucc = (σ i).castSucc := by
  simp [extendLast, Equiv.permCongr_apply]
@[simp]
theorem extendLast_last {n : Nat} (σ : Equiv.Perm (Fin n)) :
    extendLast σ (Fin.last n) = Fin.last n := by
  simp [extendLast, Equiv.permCongr_apply]
@[simp]
theorem extendLast_sign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendLast σ) = Equiv.Perm.sign σ := by
  simp [extendLast]
def extendZero {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)
@[simp]
theorem extendZero_zero {n : Nat} (σ : Equiv.Perm (Fin n)) :
    extendZero σ 0 = 0 := by
  simp [extendZero]
@[simp]
theorem extendZero_succ {n : Nat} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendZero σ i.succ = (σ i).succ := by
  simp [extendZero]
@[simp]
theorem extendZero_sign {n : Nat} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendZero σ) = Equiv.Perm.sign σ := by
  simp [extendZero]
def antiPowerPerm : (s : Nat) → Equiv.Perm (Fin (2 * s))
  | 0 => Equiv.refl _
  | s + 1 =>
      extendZero ((finRotate (2 * s + 1)).symm.trans
        (extendLast (antiPowerPerm s)))
@[simp]
theorem antiPowerPerm_sign (s : Nat) :
    Equiv.Perm.sign (antiPowerPerm s) = 1 := by
  induction s with
  | zero => simp [antiPowerPerm]
  | succ s ih =>
      simp [antiPowerPerm, ih, sign_finRotate, pow_mul]
@[simp]
theorem pairCol_succ_zero_left (s : Nat) :
    pairCol (s + 1) 0 0 = 0 := by
  ext
  simp [pairCol, pairColumnEquiv, finProdFinEquiv]
@[simp]
theorem pairCol_succ_zero_right (s : Nat) :
    pairCol (s + 1) 0 1 = (0 : Fin (2 * s + 1)).succ := by
  ext
  simp [pairCol, pairColumnEquiv, finProdFinEquiv]
@[simp]
theorem pairCol_right_castSucc_eq_left_succ {s : Nat} (q : Fin s) :
    (pairCol s q 1).castSucc = (pairCol s q 0).succ := by
  ext
  simp [pairCol, pairColumnEquiv, finProdFinEquiv]
  omega
@[simp]
theorem pairCol_succ_succ_left {s : Nat} (q : Fin s) :
    pairCol (s + 1) q.succ 0 = ((pairCol s q 1).castSucc).succ := by
  ext
  simp [pairCol, pairColumnEquiv, finProdFinEquiv]
  omega
@[simp]
theorem pairCol_succ_succ_right {s : Nat} (q : Fin s) :
    pairCol (s + 1) q.succ 1 = (pairCol s q 1).succ.succ := by
  ext
  simp [pairCol, pairColumnEquiv, finProdFinEquiv]
  omega
def antiDiagonalPairEquiv (s : Nat) : Fin s × Fin 2 ≃ Fin (2 * s) :=
  (pairColumnEquiv s).trans (antiPowerPerm s)
def referencePairEquiv (m : Nat) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  finSumFinEquiv
def naturalPairDecode (m : Nat) :
    Fin (2 * m) ⊕ Fin 4 ≃ (Fin m × Fin 2) ⊕ (Fin 2 × Fin 2) :=
  Equiv.sumCongr (pairColumnEquiv m).symm (pairColumnEquiv 2).symm
def naturalPowerEquiv (m : Nat) :
    Fin (2 * m) ⊕ Fin 4 ≃ Fin (2 * (m + 2)) :=
  finSumFinEquiv.trans (finCongr (by omega))
@[simp]
theorem naturalPowerEquiv_apply_left_value (m : Nat) (i : Fin (2 * m)) :
    ((naturalPowerEquiv m (Sum.inl i) : Fin (2 * (m + 2))) : Nat) = i := by
  rfl
@[simp]
theorem naturalPowerEquiv_apply_right_value (m : Nat) (j : Fin 4) :
    ((naturalPowerEquiv m (Sum.inr j) : Fin (2 * (m + 2))) : Nat) =
      2 * m + j := by
  rfl
def referenceAdjacentEquiv (m : Nat) :
    Fin (2 * m) ⊕ Fin 4 ≃ Fin (2 * (m + 2)) :=
  (naturalPairDecode m).trans
    (((Equiv.sumProdDistrib (Fin m) (Fin 2) (Fin 2)).symm.trans
      ((referencePairEquiv m).prodCongr (Equiv.refl (Fin 2)))).trans
        (pairColumnEquiv (m + 2)))
def pairedColumnEquiv {α β γ : Type*} (p : α ⊕ β ≃ γ) :
    (α × Fin 2) ⊕ (β × Fin 2) ≃ γ × Fin 2 :=
  (Equiv.sumProdDistrib α β (Fin 2)).symm.trans
    (p.prodCongr (Equiv.refl (Fin 2)))
@[simp]
theorem pairedColumnEquiv_apply_left {α β γ : Type*} (p : α ⊕ β ≃ γ)
    (a : α) (side : Fin 2) :
    pairedColumnEquiv p (Sum.inl (a, side)) = (p (Sum.inl a), side) := by
  rfl
@[simp]
theorem pairedColumnEquiv_apply_right {α β γ : Type*} (p : α ⊕ β ≃ γ)
    (b : β) (side : Fin 2) :
    pairedColumnEquiv p (Sum.inr (b, side)) = (p (Sum.inr b), side) := by
  rfl
def pairedTransition {α β γ : Type*} (selected reference : α ⊕ β ≃ γ) :
    Equiv.Perm ((α × Fin 2) ⊕ (β × Fin 2)) :=
  (pairedColumnEquiv selected).trans (pairedColumnEquiv reference).symm
@[simp]
theorem pairedTransition_sign {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (selected reference : α ⊕ β ≃ γ) :
    Equiv.Perm.sign (pairedTransition selected reference) = 1 := by
  let d := Equiv.sumProdDistrib α β (Fin 2)
  let σ : Equiv.Perm (α ⊕ β) := selected.trans reference.symm
  have hconj : pairedTransition selected reference =
      d.permCongr (pairBlockPermOf σ) := by
    ext x
    rcases x with (⟨a, side⟩ | ⟨b, side⟩) <;>
      simp [pairedTransition, pairedColumnEquiv, pairBlockPermOf, d, σ,
        Equiv.permCongr_apply]
  rw [hconj, Equiv.Perm.sign_permCongr, pairBlockPermOf_sign]
@[simp]
theorem pairedTransition_reference_apply {α β γ : Type*}
    (selected reference : α ⊕ β ≃ γ)
    (x : (α × Fin 2) ⊕ (β × Fin 2)) :
    pairedColumnEquiv reference (pairedTransition selected reference x) =
      pairedColumnEquiv selected x := by
  simp [pairedTransition]
def finsetComplementSubtypeEquiv {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Finset γ) : {x // x ∈ Sᶜ} ≃ {x // x ∉ S} :=
  Equiv.subtypeEquivRight (fun x ↦ by simp)
def selectedComplementPairEquiv {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) (hc : Sᶜ.card = 2) :
    Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  (Equiv.sumCongr (sortedPairEquiv S hs)
      ((sortedPairEquiv Sᶜ hc).trans (finsetComplementSubtypeEquiv S))).trans
    (Equiv.sumCompl (fun x ↦ x ∈ S))
def finsetPairedShuffle {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) (hc : Sᶜ.card = 2) :
    Equiv.Perm ((Fin m × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
  pairedTransition (selectedComplementPairEquiv S hs hc) (referencePairEquiv m)
def selectedAntiListing {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) (hc : Sᶜ.card = 2) :
    Fin (2 * m) ⊕ Fin 4 ≃ Fin (2 * (m + 2)) :=
  (naturalPairDecode m).trans
    ((pairedColumnEquiv (selectedComplementPairEquiv S hs hc)).trans
      (antiDiagonalPairEquiv (m + 2)))
def naturalFinsetShuffle {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) (hc : Sᶜ.card = 2) :
    Equiv.Perm (Fin (2 * m) ⊕ Fin 4) :=
  (selectedAntiListing S hs hc).trans (naturalPowerEquiv m).symm
def naturalPairTransition {m : Nat} (S : Finset (Fin (m + 2)))
    (hs : S.card = m) (hc : Sᶜ.card = 2) :
    Equiv.Perm (Fin (2 * m) ⊕ Fin 4) :=
  (naturalPairDecode m).symm.permCongr (finsetPairedShuffle S hs hc)
def fixedAntiPowerShuffle (m : Nat) :
    Equiv.Perm (Fin (2 * m) ⊕ Fin 4) :=
  (naturalPowerEquiv m).symm.permCongr (antiPowerPerm (m + 2))
def naturalReindexedX {R : Type*} {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → R) :
    Matrix (Fin (2 * m)) (Fin (2 * m) ⊕ Fin 4) R :=
  (widePairMatrix X).submatrix id
    ((antiDiagonalPairEquiv (m + 2)).symm ∘ naturalPowerEquiv m)
def naturalReindexedY {R : Type*} {m : Nat}
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → R) :
    Matrix (Fin 4) (Fin (2 * m) ⊕ Fin 4) R :=
  (widePairMatrix (m := 2) Y).submatrix id
    ((antiDiagonalPairEquiv (m + 2)).symm ∘ naturalPowerEquiv m)
end ColomboGeneralK2


