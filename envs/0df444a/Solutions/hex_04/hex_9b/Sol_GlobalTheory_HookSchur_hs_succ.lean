-- Prove2me | solution 1 for GlobalTheory.HookSchur.hs_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:24:06.941503+00:00
-- url     : https://prove2.me/submissions/bde96701-3453-4923-ac68-21165699b627

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)
namespace GlobalTheory.HookSchur
theorem _root_.solution (N a r : ℕ) : hs x (N + 1) (a + 1) r =
    x N * hs x (N + 1) a r + hs x N (a + 1) r +
      (if r = 0 then 0 else x N * hs x N (a + 1) (r - 1)) := rfl
end GlobalTheory.HookSchur
