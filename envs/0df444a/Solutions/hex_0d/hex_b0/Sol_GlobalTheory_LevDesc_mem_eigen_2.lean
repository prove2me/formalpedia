-- Prove2me | solution 2 for GlobalTheory.LevDesc.mem_eigen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:26.968816+00:00
-- url     : https://prove2.me/submissions/05d363f8-0ad3-410a-b5aa-02155f938427

import Mathlib
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
variable {G K R : Type} [Group G] [Field K] [CommRing R] [Algebra K R]
variable (st : G → R →ₐ[K] R)
theorem solution {χ : G →* Kˣ} {F : R} : F ∈ eigen st χ ↔ ∀ h, st h F = ((χ h : Kˣ) : K) • F := by 
  exact Iff.rfl
