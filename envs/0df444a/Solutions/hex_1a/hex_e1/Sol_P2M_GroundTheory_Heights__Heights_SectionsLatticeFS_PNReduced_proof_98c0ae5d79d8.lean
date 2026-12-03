-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PNReduced_proof_98c0ae5d79d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:21.608236+00:00
-- url     : https://prove2.me/submissions/586c6e39-2e1b-4436-aa45-8e6625432b3a

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_44.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNReduced
import Theorems.hex_9c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_isReduced_homogeneousLocalization_20bb11875882

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
namespace SectionsLatticeFS.PNReduced
theorem _root_.solution : SectionsLatticeFS.PNReduced.Statement.{u} := by
  intro A _ _ N
  have : ∀ x : projectiveSpace A N,
      _root_.IsReduced ((projectiveSpace A N).presheaf.stalk x) := fun x => by
    have := x.isPrime
    have : _root_.IsReduced (CommRingCat.of
        (HomogeneousLocalization.AtPrime (ProjSpace.grading A N)
          x.asHomogeneousIdeal.toIdeal)) :=
      SectionsLatticeFS.isReduced_homogeneousLocalization
    exact isReduced_of_injective _
      (Proj.stalkIso (ProjSpace.grading A N) x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk (projectiveSpace A N)
end SectionsLatticeFS.PNReduced
end GroundTheory.Heights₂.Heights
