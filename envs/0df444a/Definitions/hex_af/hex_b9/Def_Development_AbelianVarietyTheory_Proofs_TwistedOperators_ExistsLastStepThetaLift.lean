-- Prove2me | Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLift
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:28:33.37815+00:00
-- url     : https://prove2.me/theorems/afb99a57-44b9-5492-8095-12ceae29900f
-- title:
--   Exists Last Step Theta Lift
-- statement:
--   Definitions and structural lemmas for Exists Last Step Theta Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLastStepThetaLift.lean

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultiplicityLiftLastChainStepStatement
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepIntertwinerChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Twist.LastStepLift
end GlobalTheory.Twist.LastStepLift


