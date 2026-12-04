-- Prove2me | Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:18:29.846674+00:00
-- url     : https://prove2.me/theorems/9e973861-5074-55cc-a7dd-7a8eb5476437
-- title:
--   Ev Inj Of Is Models Of Tie
-- statement:
--   Definitions and structural lemmas for Ev Inj Of Is Models Of Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvInjOfIsModelsOfTie.lean

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.EvalAtUnitVectorFinal
end GlobalTheory.EvalAtUnitVectorFinal


