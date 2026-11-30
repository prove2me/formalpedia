-- Prove2me | Definitions.hex_fd.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RightInv
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RightInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:52:14.051548+00:00
-- url     : https://prove2.me/theorems/fdf6c34f-95a3-5be4-a75c-6f122092aebd
-- title:
--   Right Inv
-- statement:
--   Definitions and structural lemmas for Right Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RightInv.lean

import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
namespace Formalism.IndefR.Eqv
section GA
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GA
end Formalism.IndefR.Eqv
end


