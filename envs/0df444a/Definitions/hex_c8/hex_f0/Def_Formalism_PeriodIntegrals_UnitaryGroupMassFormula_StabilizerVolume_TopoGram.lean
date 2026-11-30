-- Prove2me | Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:29.480719+00:00
-- url     : https://prove2.me/theorems/c8f0b926-32eb-536a-abc7-43e1e475b825
-- title:
--   Topo Gram
-- statement:
--   Definitions and structural lemmas for Topo Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoGram.lean

import Mathlib
import Definitions.hex_4a.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.TopoGram
open Matrix
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end PI.VolStabS.TopoGram
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Matrix
open scoped TensorProduct
end PI.VolStabS


