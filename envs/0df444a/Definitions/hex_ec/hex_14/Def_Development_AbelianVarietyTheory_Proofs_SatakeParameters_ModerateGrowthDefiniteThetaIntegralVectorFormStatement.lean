-- Prove2me | Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModerateGrowthDefiniteThetaIntegralVectorFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModerateGrowthDefiniteThetaIntegralVectorFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:51.949353+00:00
-- url     : https://prove2.me/theorems/ec14e44b-1606-5e8b-a35b-f60739f99f66
-- title:
--   Moderate Growth Definite Theta Integral Vector Form Statement
-- statement:
--   Definitions and structural lemmas for Moderate Growth Definite Theta Integral Vector Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ModerateGrowthDefiniteThetaIntegralVectorFormStatement.lean

import Mathlib
import Definitions.hex_69.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModerateGrowthDefiniteThetaIntegralVectorForm
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_c9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacteristicFunctionIntegralApply
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct ComplexOrder
open MeasureTheory Formalism.IndefR.Datum Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes


