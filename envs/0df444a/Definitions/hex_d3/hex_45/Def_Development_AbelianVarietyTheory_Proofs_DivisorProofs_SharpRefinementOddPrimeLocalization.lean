-- Prove2me | Definitions.hex_d3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefinementOddPrimeLocalization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefinementOddPrimeLocalization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:59:17.772273+00:00
-- url     : https://prove2.me/theorems/d345c625-c463-5e76-9d0d-30cd11f8d9e2
-- title:
--   Sharp Refinement Odd Prime Localization
-- statement:
--   Definitions and structural lemmas for Sharp Refinement Odd Prime Localization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SharpRefinementOddPrimeLocalization.lean

import Mathlib
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsE8WeightedBundle
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedSpecializationFieldStatement
import Definitions.hex_66.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEighthPowerEndomorphismActingByMatrixStatement
import Definitions.hex_da.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ActionProductEqOneStatement
import Definitions.hex_06.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ActionRelativelyAmpleStatement
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8FibrationAlgebraicallyClosedFieldStatement
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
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
namespace GlobalTheory.Poinc.Sep.E8Fibration
end GlobalTheory.Poinc.Sep.E8Fibration


