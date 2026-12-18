-- Prove2me | Definitions.hex_15.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoUnitsAtPlaceUniformizingIdele
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoUnitsAtPlaceUniformizingIdele
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:55:30.29611+00:00
-- url     : https://prove2.me/theorems/15a6d879-b0b2-5230-a959-52ac0df607d8
-- title:
--   Two Units At Place Uniformizing Idele
-- statement:
--   Definitions and structural lemmas for Two Units At Place Uniformizing Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwoUnitsAtPlaceUniformizingIdele.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffFieldStatement
import Definitions.hex_08.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteNormalisingCharPowValuesInCoeffFieldStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLambdaCharacterNormOneIdeleEqPPowStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SystemWeightsEqShiftedCharacterExponentsStatement
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Definitions.hex_9c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiAlgUnitInert
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiAMemRange
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VEqKZeroOfNormOne
import Definitions.hex_9c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplAlgLocAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TwV.Xc.TwoUnits
end GlobalTheory.TwV.Xc.TwoUnits
end


