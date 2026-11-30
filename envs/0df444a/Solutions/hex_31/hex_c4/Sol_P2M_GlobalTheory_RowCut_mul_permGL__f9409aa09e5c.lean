-- Prove2me | solution 1 for P2M_GlobalTheory_RowCut_mul_permGL__f9409aa09e5c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:52.649904+00:00
-- url     : https://prove2.me/submissions/8b335ed6-917b-4e66-bd74-e2a796d59136

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction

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
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
variable {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.RowCut
theorem _root_.solution (σ : Equiv.Perm (Fin (m + 1))) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) :
    X * ((permGL' σ : GL (Fin (m + 1)) k) : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = X.submatrix id σ.symm := by
  show X * σ.toPEquiv.toMatrix = _
  rw [PEquiv.mul_toMatrix_toPEquiv]
end GlobalTheory.RowCut
