-- Prove2me | Definitions.hex_e4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveToricMinorModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveToricMinorModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:39:34.951485+00:00
-- url     : https://prove2.me/theorems/e4327f99-8a89-522e-9965-4674b893aee2
-- title:
--   Exists Normal Projective Toric Minor Model
-- statement:
--   Definitions and structural lemmas for Exists Normal Projective Toric Minor Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalProjectiveToricMinorModel.lean

import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinorsStatement
import Definitions.hex_12.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinGeometricOfSemistableReductionStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicFieldStatement
import Definitions.hex_f2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationExistenceAndTorsionStatementsStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SiegJoin
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
end GlobalTheory.SiegJoin
namespace GlobalTheory.SiegJoin
end GlobalTheory.SiegJoin


