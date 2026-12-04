-- Prove2me | Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:28:43.230721+00:00
-- url     : https://prove2.me/theorems/209a2cf4-133a-59d1-b31f-28cea79ef973
-- title:
--   Untilt Frobenius Laurent Series Has Sum Bound Frobenius
-- statement:
--   Definitions and structural lemmas for Untilt Frobenius Laurent Series Has Sum Bound Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius.lean

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per Filter Topology
open scoped Formalism.Per
namespace GlobalTheory.PSer.Laws
variable {l : ℕ} [Fact l.Prime]
def sz (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ) (n : ℤ) : ℝ :=
  ‖(l : ℂ_[l])‖ ^ (-n) * r ^ ((l : ℝ) ^ (n * h + j : ℤ))
end GlobalTheory.PSer.Laws
namespace GlobalTheory.PSer
open Laws
end GlobalTheory.PSer
end


