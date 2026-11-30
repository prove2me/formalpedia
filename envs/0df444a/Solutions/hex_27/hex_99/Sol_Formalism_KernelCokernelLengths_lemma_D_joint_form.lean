-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.lemma_D_joint_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:49:39.389334+00:00
-- url     : https://prove2.me/submissions/6b214f19-10e5-4191-8eca-32dfe6280a2c

import Definitions.hex_fd.hex_3b.Def_Formalism_JumpKernelCokernel_LemmaDJoint
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
import Definitions.hex_cf.hex_a2.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LemmaDJoint
import Theorems.hex_67.hex_4b.Thm_Formalism_KernelCokernelLengths_QuotientLengthJointLemmas_quot_le
import Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main
import Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.LemmaDJoint := by
  intro O _ R _ _ π R' R'' B _ _ πB j hle hstab hB hker hj
  have hN : (LinearMap.range j).map πB ≤ LinearMap.range j := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨π x, hstab ⟨x, x.2, rfl⟩⟩, hj x _⟩
  calc _ ≤ _ := Formalism.KernelCokernelLengths.LengthSplittingLemmas.main O R π R' R'' hle
    _ ≤ _ := add_le_add le_rfl ((Formalism.KernelCokernelLengths.QuotientLengthJointLemmas.quot_le O R π R' R'' B πB j hstab hker hj).trans
          (Formalism.KernelCokernelLengths.KernelCokernelLemmas.main O B hB πB _ hN))
end Formalism.KernelCokernelLengths
