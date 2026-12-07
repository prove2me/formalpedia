-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.evalAt_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:21.390483+00:00
-- url     : https://prove2.me/submissions/d8ca195c-d55c-428c-b1eb-02c4d88585a9

import Mathlib
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]
theorem solution (σ : E →+* C) (a : E) (x : C) : evalAt σ (a ⊗ₜ[ℚ] x) = σ a * x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
