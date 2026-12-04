-- Prove2me | Definitions.hex_f7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearClosedImmersionProjectiveSpaceCodimT
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearClosedImmersionProjectiveSpaceCodimT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:04:30.456755+00:00
-- url     : https://prove2.me/theorems/f79519d3-960c-5522-a313-00525f737c2b
-- title:
--   Exists Linear Closed Immersion Projective Space Codim T
-- statement:
--   Definitions and structural lemmas for Exists Linear Closed Immersion Projective Space Codim T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearClosedImmersionProjectiveSpaceCodimT.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.LinearCodimTwo
open GlobalTheory.ProjSpace GlobalTheory.Adelic
end GlobalTheory.LinearCodimTwo


