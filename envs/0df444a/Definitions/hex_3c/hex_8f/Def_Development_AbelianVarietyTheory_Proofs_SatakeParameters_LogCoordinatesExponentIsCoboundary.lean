-- Prove2me | Definitions.hex_3c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:50:38.525329+00:00
-- url     : https://prove2.me/theorems/3c8f346f-a620-501e-b589-100780c51ee8
-- title:
--   Log Coordinates Exponent Is Coboundary
-- statement:
--   Definitions and structural lemmas for Log Coordinates Exponent Is Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogCoordinatesExponentIsCoboundary.lean

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Theorems.hex_31.hex_ad.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_map_cob
import Theorems.hex_44.hex_27.Thm_Formalism_L2_Th1_B_Map_map_cob
import Theorems.hex_6f.hex_10.Thm_GlobalTheory_CurveDictionary_lgF_eq_logF
import Theorems.hex_27.hex_1b.Thm_GlobalTheory_CurveDictionary_map_cob
import Theorems.hex_fb.hex_fe.Thm_P2M_GlobalTheory_CurveDictionary_cc_lgF__58ac811d7bca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CobExactProof
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (k0ToC wToC LTIso beLT epOf BeRat)
open Formalism.InvariantFactorPaths.G7 (cob lgF IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.KerInert.BeCob (eLT vLT psiLT)
open GlobalTheory.CurveDictionary (map_cob lgF_eq_logF cc_lgF')
end GlobalTheory.CobExactProof


