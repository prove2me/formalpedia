-- Prove2me | solution 1 for GlobalTheory.GLm.Stages.tl_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:06.319339+00:00
-- url     : https://prove2.me/submissions/8ebaa172-e06d-4138-899a-56ac436b4f0d

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_d0.hex_79.Thm_GlobalTheory_GLm_Stages_entN_tl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Stages
theorem _root_.solution {i m n : ℕ} (h : i ≤ m) (A : Mt g n) : tl i (tl m A) = tl i A := by
  ext a b
  exact entN_tl A (by omega) (by omega)
end GlobalTheory.GLm.Stages
