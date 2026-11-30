-- Prove2me | Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:51:20.497608+00:00
-- url     : https://prove2.me/theorems/d2003385-056e-5144-85d4-0319019a3562
-- title:
--   Exists Unit Dvr Of Cover
-- statement:
--   Definitions and structural lemmas for Exists Unit Dvr Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.DenseGlue
end GlobalTheory.DenseGlue


