-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HarmCone.dsg_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:41:43.796578+00:00
-- url     : https://prove2.me/submissions/2c386a97-cf4d-4d34-9f0e-e51060a39160

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_04.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealFirstNilpotent
import Theorems.hex_f2.hex_a1.Thm_GlobalTheory_CompanionTheory_HarmCone_sg_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HarmCone
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.HarmCone
theorem _root_.solution (lev lev' : Fin n → ℕ) (x b : Fin n) : dsg lev lev' x b = - dsg lev lev' b x := by
  unfold dsg
  rw [sg_anti lev' x b, sg_anti lev x b]
  ring
end GlobalTheory.CompanionTheory.HarmCone
