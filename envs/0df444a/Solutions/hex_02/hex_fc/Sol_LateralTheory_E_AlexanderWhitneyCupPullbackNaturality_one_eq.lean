-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:34.940064+00:00
-- url     : https://prove2.me/submissions/c3ed93fe-7484-469e-abbc-4f1c39b8bb30

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
variable (hE : LeafEvPull)
include hE
namespace LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem _root_.solution (hX : LeafOneEx) (hU : LeafOneUniq) {q : ℕ} [NeZero q] {E : Spc} (h : Inv q E)
    (α : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0) (hα : OneProp q E α) : one q E = CohomologyClass.mk α := by
  obtain ⟨α0, hα0⟩ := hX q E h
  obtain ⟨β, hβ, hβp⟩ : ∃ β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0, CohomologyClass.mk β = one q E ∧ OneProp q E β :=
    pick_spec (P := fun c => ∃ β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0, CohomologyClass.mk β = c ∧ OneProp q E β)
      ⟨_, α0, rfl, hα0⟩
  rw [← hβ]
  exact hU q E h β α hβp hα
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
