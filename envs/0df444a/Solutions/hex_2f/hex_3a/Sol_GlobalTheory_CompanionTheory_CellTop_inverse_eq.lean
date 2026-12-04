-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.inverse_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:01:28.197821+00:00
-- url     : https://prove2.me/submissions/1ea8e236-90ea-4dbd-96d2-6e1cc4f5de50

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution {x w : R} (h : IsUnit x) (hw : x * w = 1) : Ring.inverse x = w :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel x h) hw
end GlobalTheory.CompanionTheory.CellTop
