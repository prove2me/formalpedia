-- Prove2me | Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:04:11.422007+00:00
-- url     : https://prove2.me/theorems/8e8536f4-fad1-5a77-b9ee-af659c69d824
-- title:
--   Map Deg Eq Pow Mul Card
-- statement:
--   Definitions and structural lemmas for Map Deg Eq Pow Mul Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean

import Mathlib
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_db.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapDegreeEqExpCharPowMulCardKernel
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.ZV GlobalTheory.DegKer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SemiAbelianTower
end GlobalTheory.SemiAbelianTower


