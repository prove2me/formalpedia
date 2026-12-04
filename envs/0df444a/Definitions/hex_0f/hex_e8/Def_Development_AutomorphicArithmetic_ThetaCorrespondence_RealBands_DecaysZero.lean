-- Prove2me | Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:56:12.440762+00:00
-- url     : https://prove2.me/theorems/0fe813c7-1dcc-5287-bdbb-86e7cce24544
-- title:
--   Decays Zero
-- statement:
--   Definitions and structural lemmas for Decays Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/DecaysZero.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S
namespace UpperTheory.Lit.Cusp
def wt {n : ℕ} {ε : Fin n → Bool} (g : UJ ε) : ℝ := (1 + Real.sqrt (hs (umat g))) ^ (2 * n ^ 2 + 1)
def Decays {n : ℕ} {ε : Fin n → Bool} (f : UJ ε → ℂ) : Prop := ∃ C : ℝ, ∀ g, ‖f g‖ * wt g ≤ C
end UpperTheory.Lit.Cusp
end


