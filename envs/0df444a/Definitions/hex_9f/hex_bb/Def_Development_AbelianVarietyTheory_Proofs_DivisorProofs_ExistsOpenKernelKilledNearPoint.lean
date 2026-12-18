-- Prove2me | Definitions.hex_9f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenKernelKilledNearPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenKernelKilledNearPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:34:18.594202+00:00
-- url     : https://prove2.me/theorems/9fbbe322-f623-5c23-a184-97fafb8cac7a
-- title:
--   Exists Open Kernel Killed Near Point
-- statement:
--   Definitions and structural lemmas for Exists Open Kernel Killed Near Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenKernelKilledNearPoint.lean

import Mathlib
import Definitions.hex_9e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreKilled
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalRestrictionRelAmpleLocusOpenStatement
import Definitions.hex_c1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastUnitLocusOpenStatement
import Definitions.hex_af.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelKilledOverOpenNearOfFibreStatement
import Definitions.hex_cd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreKernelKilledOfBaseFaithfullyFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
namespace GlobalTheory.KerKilledNear
end GlobalTheory.KerKilledNear


