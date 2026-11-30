-- Prove2me | Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:44:49.128987+00:00
-- url     : https://prove2.me/theorems/895b7c92-79db-53dd-8b7d-32b960717f94
-- title:
--   Norm Unit Pow Sub One
-- statement:
--   Definitions and structural lemmas for Norm Unit Pow Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]
def term (y : ℚ_[l]) (k : ℕ) : ℚ_[l] := (-1 : ℚ_[l]) ^ k * y ^ (k + 1) / ((k : ℚ_[l]) + 1)
def lg (x : ℚ_[l]) : ℚ_[l] := ∑' k : ℕ, term (x - 1) k
end GlobalTheory.PadicLogUnits


