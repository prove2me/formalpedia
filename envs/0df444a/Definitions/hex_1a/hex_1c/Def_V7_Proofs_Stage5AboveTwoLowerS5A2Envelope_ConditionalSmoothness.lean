-- Prove2me | Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:26:44.239587+00:00
-- url     : https://prove2.me/theorems/1a1c4749-e6f4-4285-a624-3865a9b3d082
-- title:
--   Conditional Smoothness
-- statement:
--   Definitions and structural lemmas for Conditional Smoothness, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ConditionalSmoothness.lean

import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
def KernelCocoerciveOnUnit (p M : ℝ) (gradPhi : Point d → Point d) : Prop :=
  ∀ u w : Point d, lpNorm p u ≤ 1 → lpNorm p w ≤ 1 →
    (lpNorm (conjugateExponent p) (gradPhi u - gradPhi w)) ^ (2 : ℕ) ≤
      M * O3.pairing (gradPhi u - gradPhi w) (u - w)
end V7.Stage5AboveTwoLowerS5A2Envelope


