-- Prove2me | Definitions.hex_5b.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousPsiT
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousPsiT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:22:58.04393+00:00
-- url     : https://prove2.me/theorems/5b76bfbe-6a80-5ed2-8789-68ec3f68ab14
-- title:
--   Continuous Psi T
-- statement:
--   Definitions and structural lemmas for Continuous Psi T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousPsiT.lean

import Definitions.hex_1b.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FatouOm
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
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
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
end Formalism.IndefR.Eqv
end


