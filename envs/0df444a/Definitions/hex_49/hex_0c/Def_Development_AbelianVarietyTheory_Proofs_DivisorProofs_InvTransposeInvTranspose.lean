-- Prove2me | Definitions.hex_49.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTransposeInvTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTransposeInvTranspose
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:48:16.746346+00:00
-- url     : https://prove2.me/theorems/490c3803-8d25-48db-b84b-9923c29f4230
-- title:
--   Inv Transpose Inv Transpose
-- statement:
--   Definitions and structural lemmas for Inv Transpose Inv Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvTransposeInvTranspose.lean

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorLiftConclusion Matrix
open scoped TensorProduct
namespace GlobalTheory.InvTransposeEnds
section General
variable {G H V W Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
end General
section Matrices
variable {k : Type} [Field k]
theorem invTranspose_invTranspose (n : ℕ) (g : GL (Fin n) k) :
    invTranspose n k (invTranspose n k g) = g := by
  apply Units.ext
  show ((invTranspose n k g)⁻¹ : GL (Fin n) k).valᵀ = g.val
  rw [← map_inv]
  show ((g⁻¹)⁻¹ : GL (Fin n) k).valᵀᵀ = g.val
  rw [inv_inv, transpose_transpose]
def swapT (k : Type) [Field k] (a c : ℕ) : GL (Fin a) k × GL (Fin c) k ≃* GL (Fin c) k × GL (Fin a) k where
  toFun g := (invTranspose c k g.2, invTranspose a k g.1)
  invFun g := (invTranspose a k g.2, invTranspose c k g.1)
  left_inv g := Prod.ext (invTranspose_invTranspose _ _) (invTranspose_invTranspose _ _)
  right_inv g := Prod.ext (invTranspose_invTranspose _ _) (invTranspose_invTranspose _ _)
  map_mul' g g' := Prod.ext (map_mul (invTranspose c k) g.2 g'.2) (map_mul (invTranspose a k) g.1 g'.1)
section Blocks
variable {b N : ℕ} (h : b + 1 = N) (h' : 1 + b = N)
variable {h h'} {w : GL (Fin N) k}
  (hw : Placing.Moves (stdSum h) ((Equiv.sumComm _ _).trans (stdSum h')) w)
include hw
end Blocks
end Matrices
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end Local
end GlobalTheory.InvTransposeEnds


