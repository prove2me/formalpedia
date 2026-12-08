-- Prove2me | solution 3 for GlobalTheory.PDivGroup.rigExtMap_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:00.686332+00:00
-- url     : https://prove2.me/submissions/9d74623c-87b3-441c-b236-e62dd954681a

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rigExtMap; try unfold H.rigOfOmega; try unfold G.rigOfOmega; first | rfl | ring | abel | norm_num | simp_all | grind)
