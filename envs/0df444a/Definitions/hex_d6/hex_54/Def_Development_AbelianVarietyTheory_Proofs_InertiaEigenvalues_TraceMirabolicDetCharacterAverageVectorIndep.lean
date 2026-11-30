-- Prove2me | Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetCharacterAverageVectorIndep
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetCharacterAverageVectorIndep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T20:31:46.75859+00:00
-- url     : https://prove2.me/theorems/d6542947-f0b6-57ee-9a0a-6291f6492f46
-- title:
--   Trace Mirabolic Det Character Average Vector Indep
-- statement:
--   Definitions and structural lemmas for Trace Mirabolic Det Character Average Vector Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetCharacterAverageVectorIndep.lean

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
namespace GlobalTheory.MirAvg
open Matrix
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.MirAvg


