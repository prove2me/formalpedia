-- Prove2me | Definitions.hex_09.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionThetaValuesAbelianPartDefinedOver
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionThetaValuesAbelianPartDefinedOver
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:31:46.718742+00:00
-- url     : https://prove2.me/theorems/090e7817-cf8b-5aa3-b80f-05132710db3b
-- title:
--   Torsion Theta Values Abelian Part Defined Over
-- statement:
--   Definitions and structural lemmas for Torsion Theta Values Abelian Part Defined Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionThetaValuesAbelianPartDefinedOver.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_11.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefOverOfFiniteOrbit
import Definitions.hex_80.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdentifications
import Definitions.hex_c8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackBaseChangeWithSquare
import Definitions.hex_96.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointPolarisedFibreImageStatement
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


