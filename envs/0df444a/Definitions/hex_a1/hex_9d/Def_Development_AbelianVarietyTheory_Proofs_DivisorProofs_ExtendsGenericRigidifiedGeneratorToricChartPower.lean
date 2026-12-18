-- Prove2me | Definitions.hex_a1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsGenericRigidifiedGeneratorToricChartPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsGenericRigidifiedGeneratorToricChartPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:25.979535+00:00
-- url     : https://prove2.me/theorems/a19d2739-0ab4-5282-87c9-1a9ff2fc9c20
-- title:
--   Extends Generic Rigidified Generator Toric Chart Power
-- statement:
--   Definitions and structural lemmas for Extends Generic Rigidified Generator Toric Chart Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendsGenericRigidifiedGeneratorToricChartPower.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_53.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullCubicalOfGenericOfExt
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqGeneratorFactorialBaseStatement
import Definitions.hex_6a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseUnitRigidifiedGenericGeneratorStatement
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalGeneratorDivBaseUnitEqGenericStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartCubExt
end GlobalTheory.ChartCubExt


