-- Prove2me | Definitions.hex_f8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaFunctionsSpannedHeckeTwistedStandardFrame
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaFunctionsSpannedHeckeTwistedStandardFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:02:03.89512+00:00
-- url     : https://prove2.me/theorems/f82e2b8c-c05d-52f8-9de0-2122b7e2f21d
-- title:
--   Theta Functions Spanned Hecke Twisted Standard Frame
-- statement:
--   Definitions and structural lemmas for Theta Functions Spanned Hecke Twisted Standard Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaFunctionsSpannedHeckeTwistedStandardFrame.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormulaStatement
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaFunctionMemSpanLocalSchrodingerModelsSplitStatement
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearModelFourierTransformExchangeStatement
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentOfIdelicCharacterAgreementStatement
import Definitions.hex_92.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardFramesReadSplitPlaceUnitaryGroupStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
namespace GlobalTheory.LinModSpan
end GlobalTheory.LinModSpan


