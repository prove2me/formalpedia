-- Prove2me | solution 1 for GlobalTheory.RowCut.sum_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:22.459824+00:00
-- url     : https://prove2.me/submissions/4d5853bf-d928-4a45-a45f-e680447a26c5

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
theorem _root_.solution (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) :
    ∑ i, piece Φ i = Φ := by
  funext p
  simp [piece, Finset.sum_apply]
end GlobalTheory.RowCut
