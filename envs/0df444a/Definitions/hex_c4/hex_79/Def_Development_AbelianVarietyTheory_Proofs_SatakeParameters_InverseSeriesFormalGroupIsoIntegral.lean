-- Prove2me | Definitions.hex_c4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:54:12.362141+00:00
-- url     : https://prove2.me/theorems/c479bc25-052d-53ce-899c-9c0a6e60fcbf
-- title:
--   Inverse Series Formal Group Iso Integral
-- statement:
--   Definitions and structural lemmas for Inverse Series Formal Group Iso Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InverseSeriesFormalGroupIsoIntegral.lean

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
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
namespace GlobalTheory.InverseSeriesIntegral
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (wToC LTIso)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.L2.KerInert.BeCob (vLT eLT)
open GlobalTheory.CurveDictionary (cc_lgF' lgF_eq_logF)
end GlobalTheory.InverseSeriesIntegral


