-- Prove2me | Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:59:50.904056+00:00
-- url     : https://prove2.me/theorems/6212dcf2-fd0b-58dc-a3be-03e39693ecdc
-- title:
--   Star Vec Mul DM
-- statement:
--   Definitions and structural lemmas for Star Vec Mul DM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
def alphaPt {r : ℕ} (κ τ : ℝ) (γ : Point ℂ (r + 1)) : ℝ :=
  κ ^ (rootPat γ).card * ∏ p ∈ rootPat γ, (tF r κ τ p.2.val / tF r κ τ p.1.val) ^ 2
section Alg3
variable {k r : ℕ} {κ τ : ℝ}
end Alg3
end Formalism.MainNotions.FrameBoundFromBesselTorus


