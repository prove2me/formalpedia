-- Prove2me | solution 2 for ReciprocityTheory.PGsh.Up.PullbackHopfOrder.mem_augIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:15.014305+00:00
-- url     : https://prove2.me/submissions/224d5bc0-5c69-41f9-993f-6b5d40818138

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.PullbackHopfOrder
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
theorem solution {X : Type} [AddCommGroup X] {M : Submodule R (X → C)} {f : X → C} :
    f ∈ augIdeal M ↔ f ∈ M ∧ f 0 = 0 := by 
  exact Iff.rfl
