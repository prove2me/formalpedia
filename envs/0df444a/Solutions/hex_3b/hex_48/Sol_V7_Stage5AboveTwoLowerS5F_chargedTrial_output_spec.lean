-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.chargedTrial_output_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:56:28.980546+00:00
-- url     : https://prove2.me/submissions/2dcb5b4a-09da-45b6-a844-6eb926818e0d

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (trial : LocalTrial d) (M D : ℝ) {eps : ℝ}
    (x0 : Point d) (history : List (Observation d))
    (hex : ∃ obs ∈ history, lpNorm (conjugateExponent p) obs.gradient ≤ eps) :
    ∃ obs ∈ history,
      (chargedTrialAlgorithm p trial M D eps).output x0 history = obs.point ∧
      lpNorm (conjugateExponent p) obs.gradient ≤ eps := by
  let obs := Classical.choose hex
  have hspec := Classical.choose_spec hex
  refine ⟨obs, hspec.1, ?_, hspec.2⟩
  change (if h : ∃ o ∈ history,
      lpNorm (conjugateExponent p) o.gradient ≤ eps then
      (Classical.choose h).point else x0) = obs.point
  rw [dif_pos hex]
end V7.Stage5AboveTwoLowerS5F
