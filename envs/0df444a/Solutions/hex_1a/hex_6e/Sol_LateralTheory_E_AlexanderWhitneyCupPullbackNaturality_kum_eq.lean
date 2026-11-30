-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.kum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:50.725114+00:00
-- url     : https://prove2.me/submissions/46aa5f67-6e0e-4add-8ab3-03c6dabccef3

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
theorem _root_.solution (hX : LeafKumEx) (hU : LeafKumUniq) {q : ℕ} [NeZero q] {X : Scheme.{0}} (u : (Γ(X, ⊤))ˣ) (h : IsUnit (q : Γ(X, ⊤)))
    (γ : Cocycle ((chains (ZMod q)).obj (sch.obj X)) (res _ (tw q 1)) 1) (hγ : KumProp q u γ) : kum q u = CohomologyClass.mk γ := by
  obtain ⟨α0, hα0⟩ := hX q u h
  obtain ⟨β, hβ, hβp⟩ : ∃ β : Cocycle ((chains (ZMod q)).obj (sch.obj X)) (res _ (tw q 1)) 1,
      CohomologyClass.mk β = kum q u ∧ KumProp q u β :=
    pick_spec (P := fun c => ∃ β : Cocycle ((chains (ZMod q)).obj (sch.obj X)) (res _ (tw q 1)) 1,
      CohomologyClass.mk β = c ∧ KumProp q u β) ⟨_, α0, rfl, hα0⟩
  rw [← hβ]
  exact hU q u h β γ hβp hγ
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
