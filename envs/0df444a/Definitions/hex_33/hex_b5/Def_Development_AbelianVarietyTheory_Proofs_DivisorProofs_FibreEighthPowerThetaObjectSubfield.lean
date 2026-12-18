-- Prove2me | Definitions.hex_33.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreEighthPowerThetaObjectSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreEighthPowerThetaObjectSubfield
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:59:22.24765+00:00
-- url     : https://prove2.me/theorems/33b5f922-ddef-5dff-8fa6-2c0bd06757d1
-- title:
--   Fibre Eighth Power Theta Object Subfield
-- statement:
--   Definitions and structural lemmas for Fibre Eighth Power Theta Object Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreEighthPowerThetaObjectSubfield.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefinementOddPrimeLocalizationStatement
import Definitions.hex_fc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefinementCoefficientFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


