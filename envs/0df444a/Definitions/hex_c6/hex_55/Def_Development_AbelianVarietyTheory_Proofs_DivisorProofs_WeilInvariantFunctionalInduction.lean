-- Prove2me | Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:15:46.495966+00:00
-- url     : https://prove2.me/theorems/c655081d-cae6-5734-9235-ae7b5f8ec950
-- title:
--   Weil Invariant Functional Induction
-- statement:
--   Definitions and structural lemmas for Weil Invariant Functional Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
namespace GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
def IsTop (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) (i : Fin (m + 1)) : Prop :=
  ∀ j, valuation k (X 0 j) ≤ valuation k (X 0 i)
def sel (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) : Fin (m + 1) := Classical.epsilon (IsTop X)
variable {Y : Type} [TopologicalSpace Y]
def piece (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (i : Fin (m + 1)) :
    Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ :=
  fun p => if sel p.2 = i then Φ p else 0
def swapH (i : Fin (m + 1)) :
    Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k ≃ₜ Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k where
  toFun p := (p.1, p.2.submatrix id (Equiv.swap 0 i))
  invFun p := (p.1, p.2.submatrix id (Equiv.swap 0 i))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.matrix_submatrix _ _)
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.matrix_submatrix _ _)
def permGL' (σ : Equiv.Perm (Fin (m + 1))) : GL (Fin (m + 1)) k :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm], by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]⟩
end GlobalTheory.RowCut


