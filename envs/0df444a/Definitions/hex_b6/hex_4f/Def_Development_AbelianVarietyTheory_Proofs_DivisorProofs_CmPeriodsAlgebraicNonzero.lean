-- Prove2me | Definitions.hex_b6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodsAlgebraicNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodsAlgebraicNonzero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:06:23.224121+00:00
-- url     : https://prove2.me/theorems/b64f9553-6cef-5503-adf0-972137f1a7db
-- title:
--   Cm Periods Algebraic Nonzero
-- statement:
--   Definitions and structural lemmas for Cm Periods Algebraic Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodsAlgebraicNonzero.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatingIntegerStatement
import Definitions.hex_00.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDeRhamEigenspaceCorankLeTwoStatement
import Definitions.hex_13.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicEndomorphismCorankDeRhamStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EigenFunctional
end GlobalTheory.EigenFunctional
namespace GlobalTheory.EigenFunctional
end GlobalTheory.EigenFunctional


