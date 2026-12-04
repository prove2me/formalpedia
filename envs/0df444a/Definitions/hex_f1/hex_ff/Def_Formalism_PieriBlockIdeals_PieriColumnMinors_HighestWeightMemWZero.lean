-- Prove2me | Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:38.741437+00:00
-- url     : https://prove2.me/theorems/f1ffcb59-e590-5210-bd71-5c78586c0a2d
-- title:
--   Highest Weight Mem WZero
-- statement:
--   Definitions and structural lemmas for Highest Weight Mem WZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
def hwV (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w) : VQ p q w lam2 :=
  ⟨hw ℚ le_rfl (LD.blockWt p q w lam2), hwMem ℚ _ _ le_rfl _ (LD.ld_blockWt_anti p q w lam2 ha hb)⟩
end Formalism.CohomologicalDescent.LR


