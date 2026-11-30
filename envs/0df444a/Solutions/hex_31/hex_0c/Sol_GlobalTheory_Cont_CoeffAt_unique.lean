-- Prove2me | solution 1 for GlobalTheory.Cont.CoeffAt.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:06.905052+00:00
-- url     : https://prove2.me/submissions/abe51365-7c72-4648-b005-7f76a2fe7339

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_Cont_laurentConst_unique
import Theorems.hex_29.hex_e2.Thm_GlobalTheory_Cont_IsExtAt_coeffAt_iff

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
namespace CoeffAt
theorem _root_.solution (a : CoeffAt h s₀ n c) (b : CoeffAt h s₀ n c') : c = c' := by
  obtain ⟨H, ha, hca⟩ := a
  exact laurentConst_unique hca (ha.coeffAt_iff.mp b)
end CoeffAt
end GlobalTheory.Cont
