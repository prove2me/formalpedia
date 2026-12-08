-- Prove2me | solution 3 for UnitaryThetaMoves.norm_units_zpow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:16.767054+00:00
-- url     : https://prove2.me/submissions/7fd817c8-0590-4641-aa7a-047649cd460e

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
theorem solution (x : Cˣ) (z : ℤ) : ‖((x ^ z : Cˣ) : C)‖ = ‖(x : C)‖ ^ z := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
