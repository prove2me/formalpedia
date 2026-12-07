-- Prove2me | solution 2 for GlobalTheory.LKTrip.mem_uGroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:50.253386+00:00
-- url     : https://prove2.me/submissions/09ac4e33-fd55-42ed-b632-5de47a500e26

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable {S A : Type*} [Ring S] [CommRing A] [Algebra A S]
theorem solution {σ : S →+* Sᵐᵒᵖ} {x : Sˣ × Aˣ} :
    x ∈ uGroup σ ↔ ((x.1 : Sˣ) : S) * (σ ((x.1 : Sˣ) : S)).unop = algebraMap A S ((x.2 : Aˣ) : A) := by 
  exact Iff.rfl
