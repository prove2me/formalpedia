-- Prove2me | Definitions.hex_a0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhEquivShortWeierstrassModel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhEquivShortWeierstrassModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:29.047488+00:00
-- url     : https://prove2.me/theorems/a0e167f3-40e2-523a-8f4d-84ec80a9dc8d
-- title:
--   Ph Equiv Short Weierstrass Model
-- statement:
--   Definitions and structural lemmas for Ph Equiv Short Weierstrass Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhEquivShortWeierstrassModel.lean

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_7a.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_InVarAddInVarNeZero
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Theorems.hex_6f.hex_10.Thm_GlobalTheory_CurveDictionary_lgF_eq_logF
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
namespace GlobalTheory.ShortModelTie
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.KerInert.BeCob
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (k0ToC wToC LTIso)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.DworkPowerSeriesWeights (Integral)
open GlobalTheory.CurveDictionary (lgF_eq_logF cc_lgF')
end GlobalTheory.ShortModelTie


