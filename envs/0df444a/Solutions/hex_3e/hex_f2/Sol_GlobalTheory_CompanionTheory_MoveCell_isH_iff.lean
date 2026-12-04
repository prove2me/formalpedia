-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MoveCell.isH_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:02:20.500768+00:00
-- url     : https://prove2.me/submissions/2011aad0-ed52-4150-8c8a-f5c696f13d16

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n] {E : Type} [Field E] [CharZero E]
namespace GlobalTheory.CompanionTheory.MoveCell
theorem _root_.solution (σ : E →+* E) (y : Matrix n n E) : IsH σ y ↔ ∀ i j, σ (y j i) = y i j := by
  unfold IsH
  rw [← Matrix.ext_iff]
  rfl
end GlobalTheory.CompanionTheory.MoveCell
