-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.comap_coordBlowupSubstMap_coordSubspaceIdeal_singleton_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T08:57:51.855364+00:00
-- url     : https://prove2.me/submissions/d47bfbda-6d2e-41f3-b14a-2d5582809bdc

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Theorems.hex_17.hex_62.Thm_FunctorialResolution_EmbeddedResolution_coordSubspaceIdeal_singleton
import Theorems.hex_dc.hex_a2.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord_of_mem
import Theorems.hex_db.hex_79.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_ofIdealTop_bf5846d67e16db07
import Theorems.hex_ea.hex_11.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_ofIdealTop_mul_690258dfc4cf6c74


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordSubspaceIdeal k m {j}).comap (coordBlowupSubstMap k m S s) =
      coordSubspaceIdeal k m {j} * coordSubspaceIdeal k m {s} := by
  rw [coordSubspaceIdeal_singleton, coordSubspaceIdeal_singleton,
    Scheme.IdealSheafData.comap_ofIdealTop,
    ← Scheme.IdealSheafData.ofIdealTop_mul, Ideal.map_span, Set.image_singleton,
    coordBlowupSubstMap_appTop_coord_of_mem k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]
end FunctorialResolution.EmbeddedResolution
