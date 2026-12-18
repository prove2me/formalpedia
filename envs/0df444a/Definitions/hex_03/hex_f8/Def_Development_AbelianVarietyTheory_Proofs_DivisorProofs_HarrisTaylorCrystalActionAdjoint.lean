-- Prove2me | Definitions.hex_03.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:43:28.903127+00:00
-- url     : https://prove2.me/theorems/03f8fb3d-7529-50b6-8424-5ff84c71ae5a
-- title:
--   Harris Taylor Crystal Action Adjoint
-- statement:
--   Definitions and structural lemmas for Harris Taylor Crystal Action Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorCrystalActionAdjoint.lean

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.HTCount
end GlobalTheory.HTCount


