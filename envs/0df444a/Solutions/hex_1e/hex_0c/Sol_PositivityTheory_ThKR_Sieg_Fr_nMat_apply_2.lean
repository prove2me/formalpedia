-- Prove2me | solution 2 for PositivityTheory.ThKR.Sieg.Fr.nMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:48.950283+00:00
-- url     : https://prove2.me/submissions/8d753116-6559-4c3c-a2ab-04f862dbfaaf

import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
variable [Invertible (2 : R)]
theorem solution (h : Fr s J X Y) (x : Heis h.β) :
    h.nMat x = eich s J X x.1.1 (x.2.1 - (⅟2 : R) • (cT s x.1.1 * J * x.1.1)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
