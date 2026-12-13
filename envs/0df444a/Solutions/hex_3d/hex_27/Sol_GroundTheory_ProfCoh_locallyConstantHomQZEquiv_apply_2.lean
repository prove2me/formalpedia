-- Prove2me | solution 2 for GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:49.19017+00:00
-- url     : https://prove2.me/submissions/397a4439-d1c5-4f86-8d48-ab13c7723e12

import Mathlib
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_eb.hex_37.Def_GroundTheory_ProfiniteCohomology_CharactersDefs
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
variable (G : Type*) [Group G] [TopologicalSpace G] (M : Type*) [AddCommGroup M]
variable {G}
theorem solution (χ : locallyConstantHom G (AddCircle (1 : ℚ)))
    (g : Additive G) :
    locallyConstantHomQZEquiv G χ g = QZ.toAddCircle.symm (χ.1 g) := by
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
  | (try unfold locallyConstantHomQZEquiv; try unfold QZ.toAddCircle.symm; first | rfl | simp_all | ring | omega | grind | aesop)
