-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.coe_map_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:31.907212+00:00
-- url     : https://prove2.me/submissions/19623bd6-354a-4408-8a56-2cb496d3be32

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
theorem solution (K : Subgroup G) :
    ((K.map e.toMulEquiv.toMonoidHom : Subgroup H) : Set H) = e '' (K : Set G) := by 
  rfl
