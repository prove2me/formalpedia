-- Prove2me | solution 1 for GlobalTheory.T.exists_primitive_with_cotangent_of_dual_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:59:14.921482+00:00
-- url     : https://prove2.me/submissions/54e338d9-10f4-4a5b-8c13-20f411662081

import Mathlib
import Definitions.hex_fd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveWithCotangentOfDualHeightOne
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveWithCotangentOfDualHeightOneStatement
import Theorems.hex_2d.hex_53.Thm_GlobalTheory_PDiv_exists_primitive_dUnit_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [Module.Finite K H], (∀ φ ∈ augIdeal K (CartierDual K H), φ ^ p = 0) → ∀ w : Cot K H, ∃ b : H, cobOne K H b = 0 ∧ dUnit K b = w := by
  first | exact @GlobalTheory.PDiv.exists_primitive_dUnit_eq | exact GlobalTheory.PDiv.exists_primitive_dUnit_eq | (intros; apply GlobalTheory.PDiv.exists_primitive_dUnit_eq <;> assumption)
end _root_.GlobalTheory.T
