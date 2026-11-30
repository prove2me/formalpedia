-- Prove2me | solution 1 for GlobalTheory.T.closedImmersion_residueField_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:21.04047+00:00
-- url     : https://prove2.me/submissions/a344a11a-dcd0-48cc-912e-066b696531ea

import Mathlib
import Definitions.hex_b0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjective
import Mathlib
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjectiveStatement
import Theorems.hex_c9.hex_ba.Thm_GlobalTheory_residueFieldMap_surjective_of_isClosedImmersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (i : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i] (x : X), Function.Surjective (i.residueFieldMap x).hom := by
  first | exact @GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion | exact GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion | (intros; apply GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion <;> assumption)
end _root_.GlobalTheory.T
