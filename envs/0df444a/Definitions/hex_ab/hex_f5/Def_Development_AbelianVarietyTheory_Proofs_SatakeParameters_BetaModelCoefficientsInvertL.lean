-- Prove2me | Definitions.hex_ab.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaModelCoefficientsInvertL
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaModelCoefficientsInvertL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:01:39.367253+00:00
-- url     : https://prove2.me/theorems/abf57611-e93e-5036-98e5-cac9706ebed1
-- title:
--   Beta Model Coefficients Invert L
-- statement:
--   Definitions and structural lemmas for Beta Model Coefficients Invert L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BetaModelCoefficientsInvertL.lean

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BeCoefficients
open Formalism.MainNotions.FormalGroupSystem
open Formalism.MainNotions.GL3Theta (G1 ModelOverW)
open Formalism.L2.G.Pend (k0ToC)
end GlobalTheory.BeCoefficients


