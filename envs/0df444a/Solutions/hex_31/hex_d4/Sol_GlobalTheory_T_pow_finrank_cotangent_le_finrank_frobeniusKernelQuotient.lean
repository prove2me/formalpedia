-- Prove2me | solution 1 for GlobalTheory.T.pow_finrank_cotangent_le_finrank_frobeniusKernelQuotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:33:08.851875+00:00
-- url     : https://prove2.me/submissions/08be71ff-44b2-4f0b-b31f-12755bfb0db5

import Mathlib
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuotiStatement
import Theorems.hex_fb.hex_f5.Thm_GlobalTheory_PDiv_FrobKerOrder_pow_finrank_cot_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k H : Type) [Field k] [CharP k p] [CommRing H] [HopfAlgebra k H] [Module.Finite k H], p ^ Module.finrank k (Cot k H) ≤ Module.finrank k (H ⧸ frobKerIdeal p k H) := by
  first | exact @GlobalTheory.PDiv.FrobKerOrder.pow_finrank_cot_le | exact GlobalTheory.PDiv.FrobKerOrder.pow_finrank_cot_le | (intros; apply GlobalTheory.PDiv.FrobKerOrder.pow_finrank_cot_le <;> assumption)
end _root_.GlobalTheory.T
