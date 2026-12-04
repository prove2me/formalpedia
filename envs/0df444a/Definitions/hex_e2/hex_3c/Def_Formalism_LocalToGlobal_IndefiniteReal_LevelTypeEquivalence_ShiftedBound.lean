-- Prove2me | Definitions.hex_e2.hex_3c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:51.619486+00:00
-- url     : https://prove2.me/theorems/e23c4e22-ef7d-55bc-9f43-defd33697d45
-- title:
--   Shifted Bound
-- statement:
--   Definitions and structural lemmas for Shifted Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ShiftedBound.lean

import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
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


