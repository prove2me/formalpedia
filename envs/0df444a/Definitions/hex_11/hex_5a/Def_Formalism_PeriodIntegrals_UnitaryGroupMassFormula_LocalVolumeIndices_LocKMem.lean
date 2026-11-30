-- Prove2me | Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:51.588585+00:00
-- url     : https://prove2.me/theorems/115abacf-5df5-5422-bbc0-f1aa9c986f47
-- title:
--   Loc KMem
-- statement:
--   Definitions and structural lemmas for Loc KMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocKMem.lean

import Mathlib
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
end PI.MassDataKppVolLemmas


