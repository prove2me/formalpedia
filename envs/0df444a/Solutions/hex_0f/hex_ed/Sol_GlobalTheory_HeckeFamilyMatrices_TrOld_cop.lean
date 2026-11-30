-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.TrOld.cop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:43.58017+00:00
-- url     : https://prove2.me/submissions/83d9f99a-db8d-44b4-8817-841f4adaeb5b

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
include h
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
theorem _root_.solution : IsCoprime (N : ℤ) (l : ℤ) := ⟨-a, b, by linear_combination h⟩
end GlobalTheory.HeckeFamilyMatrices.TrOld
