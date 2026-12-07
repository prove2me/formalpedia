-- Prove2me | solution 2 for GlobalTheory.PDivGroup.rigExtMap_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:06.568802+00:00
-- url     : https://prove2.me/submissions/91df027a-35cc-42ea-bb8a-3466b6c82d17

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_45.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqZeroOfCobOneEqZero_fe26957659067348
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O : Type} [CommRing O] (G H K : PDivGroup p O)
variable {G H K}
variable [Fact p.Prime]
theorem solution (f : G ⟶ H) (w : H.omega) :
    rigExtMap f (H.rigOfOmega w) = G.rigOfOmega (omegaMap G H f w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
