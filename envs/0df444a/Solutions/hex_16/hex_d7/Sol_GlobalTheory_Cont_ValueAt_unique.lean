-- Prove2me | solution 1 for GlobalTheory.Cont.ValueAt.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:13:22.413196+00:00
-- url     : https://prove2.me/submissions/ccf945e2-2305-4dcd-b865-e14c0f1a454f

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_Cont_laurentConst_unique
import Theorems.hex_9e.hex_c7.Thm_GlobalTheory_Cont_IsExtAt_valueAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
namespace ValueAt
theorem _root_.solution (a : ValueAt h s₀ c) (b : ValueAt h s₀ c') : c = c' := by
  obtain ⟨H, ha, hca⟩ := a
  exact laurentConst_unique hca (ha.valueAt_iff.mp b)
end ValueAt
end GlobalTheory.Cont
