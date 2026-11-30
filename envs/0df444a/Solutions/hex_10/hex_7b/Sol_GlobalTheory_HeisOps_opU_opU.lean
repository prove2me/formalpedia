-- Prove2me | solution 1 for GlobalTheory.HeisOps.opU_opU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:52.577988+00:00
-- url     : https://prove2.me/submissions/fe6f89c0-4064-41b4-87de-3f0e4b52d33d

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_HeisOps_hf_add_left
import Theorems.hex_ed.hex_aa.Thm_GlobalTheory_HeisOps_hf_add_right
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_HeisOps_hf_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.HeisOps
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HeisOps
theorem _root_.solution (h : Hm.IsHermitian) (x y : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ) :
    opU Hm x (opU Hm y F) = fun z =>
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (((hf Hm x y).im : ℝ) : ℂ)) * opU Hm (x + y) F z := by
  funext z
  simp only [opU]
  rw [add_assoc z x y, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  simp only [hf_add_left, hf_add_right]
  have e := Complex.sub_conj (hf Hm x y)
  rw [hf_swap h x y]
  push_cast at e
  linear_combination (-(Real.pi : ℂ) / 2) * e
end GlobalTheory.HeisOps
