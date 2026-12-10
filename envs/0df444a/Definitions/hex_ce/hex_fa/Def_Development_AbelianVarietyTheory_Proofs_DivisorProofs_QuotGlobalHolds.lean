-- Prove2me | Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotGlobalHolds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotGlobalHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:40:04.658912+00:00
-- url     : https://prove2.me/theorems/cefaedb7-5de6-523d-9ec6-376da9bba77f
-- title:
--   Quot Global Holds
-- statement:
--   Definitions and structural lemmas for Quot Global Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotGlobalHolds.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GlueSchemesOverOpensAlongCocycle
import Definitions.hex_05.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianQuotientAffineCoverStatement
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalQuotientTransitionIsomorphismsStatement
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalQuotientTransitionCocycleStatement
import Definitions.hex_a4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedQuotientMapOfLocalQuotientsStatement
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackGluedQuotientKernelPairOfCoverStatement
import Definitions.hex_62.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedQuotientMapFiniteFlatSurjectiveStatement
import Definitions.hex_f8.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfChartsSurjectiveImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IwLevel
end GlobalTheory.IwLevel


