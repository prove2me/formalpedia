-- Prove2me | Definitions.hex_89.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StalkKrullDimension
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StalkKrullDimension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:06:59.221874+00:00
-- url     : https://prove2.me/theorems/89abf07a-e58d-4e45-afb0-e3d085842ee1
-- title:
--   Stalk Krull Dimension
-- statement:
--   Definitions and structural lemmas for Stalk Krull Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/EtaleCoordinates/StalkKrullDimension.lean

import Mathlib
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_48.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_AffineSpaceJacobson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution
noncomputable def fromSpecStalkPoint (X : Scheme.{u}) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) : X :=
  (X.fromSpecStalk x).base p
end FunctorialResolution.EmbeddedResolution


