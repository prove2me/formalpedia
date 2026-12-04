-- Prove2me | Definitions.hex_9b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomPointsFactorHenselianOfSpecializes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomPointsFactorHenselianOfSpecializes
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:27:11.190414+00:00
-- url     : https://prove2.me/theorems/9b12be01-10ab-5363-8ae4-5eeaea834b78
-- title:
--   Geom Points Factor Henselian Of Specializes
-- statement:
--   Definitions and structural lemmas for Geom Points Factor Henselian Of Specializes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeomPointsFactorHenselianOfSpecializes.lean

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
import Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineRingHomPairOfSpecializesStatement
import Definitions.hex_b7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDomainExtensionWithMonicRootsStatement
import Definitions.hex_a3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendOfIsIntegralIsAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel GlobalTheory.UPelLevel
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory
open Polynomial
end GlobalTheory


