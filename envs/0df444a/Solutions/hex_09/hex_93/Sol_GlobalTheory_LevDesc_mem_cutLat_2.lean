-- Prove2me | solution 2 for GlobalTheory.LevDesc.mem_cutLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:52.197385+00:00
-- url     : https://prove2.me/submissions/818751c3-946c-4fa8-89fe-8977d5a7772f

import Mathlib
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
variable {G K R O : Type} [Group G] [Field K] [CommRing R] [Algebra K R] [CommRing O] [Algebra O K]
  {C : Submodule K R} [Module O C] [IsScalarTower O K C]
theorem solution {N : Submodule O C} {T : Module.End K R} {F : C} :
    F ∈ cutLat N T ↔ F ∈ N ∧ ∃ x ∈ spanQ N, T x = F := by 
  exact Iff.rfl
