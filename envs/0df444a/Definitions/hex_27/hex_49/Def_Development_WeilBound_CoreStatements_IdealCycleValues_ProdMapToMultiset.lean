-- Prove2me | Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- name    : Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:19.819851+00:00
-- url     : https://prove2.me/theorems/274990f2-a71b-4a66-9a99-a90bbe73b0e9
-- title:
--   Prod Map To Multiset
-- statement:
--   Definitions and structural lemmas for Prod Map To Multiset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
def evL (φ : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ := (basisMonomials σ ℝ).constr ℝ φ
end
end BaseChangeColon


