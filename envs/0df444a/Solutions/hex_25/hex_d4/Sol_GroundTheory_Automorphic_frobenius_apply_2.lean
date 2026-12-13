-- Prove2me | solution 2 for GroundTheory.Automorphic.frobenius_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:01:00.812486+00:00
-- url     : https://prove2.me/submissions/a72d4f97-2db1-4574-a755-04c617a4f41b

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_9f.hex_ce.Def_GroundTheory_AutomorphicForms_Induction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
variable [IsTopologicalGroup G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
variable {π}
theorem solution (hπ : IsSmooth π) (Φ : Representation.IntertwiningMap π (indRep H σ))
    (v : V) : frobenius H σ hπ Φ v = (Φ v : G → W) 1 := by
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
