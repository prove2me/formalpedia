-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.lowerKernelPhi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:02:38.77282+00:00
-- url     : https://prove2.me/submissions/66396904-4c8e-4b67-be9e-9f654eb7b481

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {r0 theta : ℝ} (x : Point d) :
    0 ≤ lowerKernelPhi r0 theta x := by
  unfold lowerKernelPhi
  positivity
end V7.Stage5AboveTwoLower
