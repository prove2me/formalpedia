-- Prove2me | Definitions.hex_a8.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobPhase
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobPhase
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:37.140443+00:00
-- url     : https://prove2.me/theorems/a857e4e0-1357-5fec-b119-769bb6d73c53
-- title:
--   Sob Phase
-- statement:
--   Definitions and structural lemmas for Sob Phase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobPhase.lean

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Eqv
end


