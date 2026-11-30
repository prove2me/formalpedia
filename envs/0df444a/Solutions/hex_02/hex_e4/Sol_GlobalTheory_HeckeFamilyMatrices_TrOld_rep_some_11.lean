-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.TrOld.rep_some_11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:10:17.994193+00:00
-- url     : https://prove2.me/submissions/dff64887-2df6-44aa-a888-8c7786387f29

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
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
theorem _root_.solution (j : Fin l) : mat (rep N l a b h (some j)) 1 1 = (N : ℤ) * (j : ℕ) + l * b := rfl
end GlobalTheory.HeckeFamilyMatrices.TrOld
