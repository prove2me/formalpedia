-- Prove2me | Definitions.hex_8e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftAbelianSchemeOfSquareZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftAbelianSchemeOfSquareZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:33:18.051481+00:00
-- url     : https://prove2.me/theorems/8e7c81f0-5074-5648-9005-d0d2291af22a
-- title:
--   Grothendieck Messing Lift Abelian Scheme Of Square Zero
-- statement:
--   Definitions and structural lemmas for Grothendieck Messing Lift Abelian Scheme Of Square Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftAbelianSchemeOfSquareZero.lean

import Mathlib
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReductionStatement
import Definitions.hex_3c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsAbelianSchemeSmoothLiftNilpotentStatement
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionLiftSmoothNilpotentThickeningStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftShearMapSquareZeroAbelianSchemesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqLift
end GlobalTheory.SqLift


