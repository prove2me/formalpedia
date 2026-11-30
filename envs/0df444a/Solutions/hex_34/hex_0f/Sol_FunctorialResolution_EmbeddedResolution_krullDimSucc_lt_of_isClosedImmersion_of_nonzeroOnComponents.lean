-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.krullDimSucc_lt_of_isClosedImmersion_of_nonzeroOnComponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:25:30.023339+00:00
-- url     : https://prove2.me/submissions/51f0d096-c703-4e32-a563-999d00b0a3fe

import Mathlib
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_b7.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_CoordinateIdealOrderOne
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_a7.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_KrullDimClosedSubset
import Definitions.hex_50.hex_72.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FiniteKrullDim
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_82.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_ClosedImmersionKrullDim
import Theorems.hex_30.hex_27.Thm_FunctorialResolution_EmbeddedResolution_krullDimSucc_lt_of_homeomorph_isClosed
import Theorems.hex_d0.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_topologicalKrullDim_lt_top_of_finiteType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (hker : NonzeroOnComponents τ.ker) :
    krullDimSucc X < krullDimSucc X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    topologicalKrullDim_lt_top_of_finiteType p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have hemb : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine krullDimSucc_lt_of_homeomorph_isClosed X' X (Set.range ⇑τ.base) hemb.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin hemb.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact hker C hC (hsub.trans τ.range_subset_ker_support)
end FunctorialResolution.EmbeddedResolution
