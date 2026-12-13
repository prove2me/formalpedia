-- Prove2me | solution 2 for GroundTheory.ProfCoh.funDiagRepresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:49.202381+00:00
-- url     : https://prove2.me/submissions/0fccf7ce-18b0-4162-a03b-f697915e90d1

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
universe u
variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
theorem solution (X : Type*) [MulAction G X] (ρ : Representation k G V) (g : G)
    (F : X → V) (x : X) : funDiagRepresentation X ρ g F x = ρ g (F (g⁻¹ • x)) := by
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
  | (try unfold funDiagRepresentation; first | rfl | simp_all | ring | omega | grind | aesop)
