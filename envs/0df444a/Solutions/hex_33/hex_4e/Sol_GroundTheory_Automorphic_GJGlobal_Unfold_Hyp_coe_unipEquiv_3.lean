-- Prove2me | solution 3 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.coe_unipEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:33.06634+00:00
-- url     : https://prove2.me/submissions/373b0695-fbbf-4635-8b50-1a3fff352399

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
variable {ν : Measure V} {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G}
  {S : G → V →+ V}
theorem solution (h : Hyp ν u L D Λ E S) (ξ : L) : (((h.unipEquiv ξ : h.unipSubgroup) : Λ) : G) = u ξ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
