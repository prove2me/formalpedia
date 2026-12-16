-- Prove2me | Definitions.hex_59.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInCompleteDVRsFiniteResidue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:37.876257+00:00
-- url     : https://prove2.me/theorems/59a74a0f-f5bb-5492-998d-717a831915b6
-- title:
--   Dvd Of Dvd In Complete DVRs Finite Residue
-- statement:
--   Definitions and structural lemmas for Dvd Of Dvd In Complete DVRs Finite Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfDvdInCompleteDVRsFiniteResidue.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteResidueCharZeroAvoidingStatement
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyEven
end GlobalTheory.KeyEven


