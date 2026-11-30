-- Prove2me | solution 1 for GlobalTheory.GLm.Stages.toG_tl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:10.429892+00:00
-- url     : https://prove2.me/submissions/e32ff1a7-2810-4435-a105-e0d1426b9be6

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_GLm_Stages_tl_mul
import Theorems.hex_06.hex_ec.Thm_GlobalTheory_GLm_Stages_coe_toG_tl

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
theorem _root_.solution {m : ℕ} (a : Gn g (m + 1)) (ha : a ∈ mir g (m + 1)) (b : Gn g (m + 1))
    (hb : b ∈ mir g (m + 1)) :
    toG (tl m ((a * b : Gn g (m + 1)) : Mt g (m + 1))) =
      toG (tl m (a : Mt g (m + 1))) * toG (tl m (b : Mt g (m + 1))) := by
  apply Units.ext
  rw [coe_toG_tl ((mir g (m + 1)).mul_mem ha hb), Units.val_mul (toG _), coe_toG_tl ha, coe_toG_tl hb, Units.val_mul,
    tl_mul _ hb]
end GlobalTheory.GLm.Stages
