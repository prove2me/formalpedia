-- Prove2me | solution 1 for GlobalTheory.HermOpBound.norm_comb_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:16.03117+00:00
-- url     : https://prove2.me/submissions/d9e8edef-3f85-4e7d-95ee-a59cc24e905f

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Theorems.hex_c6.hex_8f.Thm_GlobalTheory_HermOpBound_norm_single_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (a b : Fin n) (s : ℂ) (hs : ‖s‖ = 1) :
    ‖(Pi.single a (1:ℂ) : Fin n → ℂ) + s • Pi.single b 1‖ ^ 2 ≤ 4 := by
  have h1 : ‖(Pi.single a (1:ℂ) : Fin n → ℂ) + s • Pi.single b 1‖ ≤ 2 := by
    calc _ ≤ ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ + ‖s • (Pi.single b (1:ℂ) : Fin n → ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_smul, hs, one_mul]
        exact add_le_add (norm_single_le a) (norm_single_le b)
      _ = 2 := by norm_num
  have h0 := norm_nonneg ((Pi.single a (1:ℂ) : Fin n → ℂ) + s • Pi.single b 1)
  nlinarith
end GlobalTheory.HermOpBound
