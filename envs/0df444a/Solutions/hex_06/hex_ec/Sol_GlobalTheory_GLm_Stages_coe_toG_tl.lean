-- Prove2me | solution 1 for GlobalTheory.GLm.Stages.coe_toG_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:04:28.740418+00:00
-- url     : https://prove2.me/submissions/6a920c16-95f9-44c3-b2a4-492bf36d933e

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_GLm_Stages_tl_mul
import Theorems.hex_de.hex_7d.Thm_GlobalTheory_GLm_Stages_tl_one
import Theorems.hex_de.hex_3e.Thm_GlobalTheory_GLm_Stages_coe_toG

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
theorem _root_.solution {m : ℕ} {w : Gn g (m + 1)} (hw : w ∈ mir g (m + 1)) :
    ((toG (tl m (w : Mt g (m + 1))) : Gn g m) : Mt g m) = tl m (w : Mt g (m + 1)) := by
  refine coe_toG (IsUnit.of_mul_eq_one (tl m ((w⁻¹ : Gn g (m + 1)) : Mt g (m + 1))) ?_)
  rw [← tl_mul _ ((mir g (m + 1)).inv_mem hw), Units.mul_inv, tl_one]
end GlobalTheory.GLm.Stages
