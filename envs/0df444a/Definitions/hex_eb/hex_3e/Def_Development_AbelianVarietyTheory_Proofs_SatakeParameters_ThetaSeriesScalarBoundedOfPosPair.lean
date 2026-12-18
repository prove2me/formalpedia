-- Prove2me | Definitions.hex_eb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesScalarBoundedOfPosPair
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesScalarBoundedOfPosPair
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:57:35.355664+00:00
-- url     : https://prove2.me/theorems/eb3eeb59-aba5-5dfa-a0c6-cb8994991774
-- title:
--   Theta Series Scalar Bounded Of Pos Pair
-- statement:
--   Definitions and structural lemmas for Theta Series Scalar Bounded Of Pos Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaSeriesScalarBoundedOfPosPair.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_9c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiAlgUnitInert
import Definitions.hex_ca.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeterminantIdealNormOneAndCharUnitarySmulStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SystemWeightsEqShiftedCharacterExponentsStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLambdaCharacterNormOneIdeleEqPPowStatement
import Definitions.hex_bb.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLengthStatement
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Theorems.hex_f6.hex_70.Thm_Formalism_L2_KerInert_ScalM_lamC_inv_mem
import Theorems.hex_54.hex_29.Thm_Formalism_L2_KerInert_ScalM_lamC_mul_mem
import Theorems.hex_e0.hex_6a.Thm_Formalism_L2_KerInert_ScalM_lamC_zpow_mem
import Theorems.hex_e2.hex_25.Thm_Formalism_L2_KerInert_ScalM_qbar_zpow_mem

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
open Formalism.L2.KerInert.ScalM (qbar_zpow_mem lamC_mul_mem lamC_inv_mem lamC_zpow_mem)
noncomputable section
namespace GlobalTheory.TwV.Xc
end GlobalTheory.TwV.Xc


