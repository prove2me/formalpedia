-- Prove2me | solution 1 for GlobalTheory.RowCut.piece_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:52.429253+00:00
-- url     : https://prove2.me/submissions/228ec64c-9863-4b86-9539-cb6a42ae03ad

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
import Theorems.hex_69.hex_d5.Thm_GlobalTheory_RowCut_sel_ne_zero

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
theorem _root_.solution {Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ}
    (hrow : ∀ y X, X 0 = 0 → Φ (y, X) = 0) (i : Fin (m + 1)) (y : Y)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) (hX : X 0 i = 0) : piece Φ i (y, X) = 0 := by
  simp only [piece]
  split_ifs with h
  · by_cases h0 : X 0 = 0
    · exact hrow y X h0
    · exact absurd (h ▸ hX) (sel_ne_zero h0)
  · rfl
end GlobalTheory.RowCut
