-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.exists_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:41.966231+00:00
-- url     : https://prove2.me/submissions/963df654-42c6-40c9-87b3-5e3112c7bd94

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {J : Type} [Preorder J] {X : Scheme.{0}} (r : J → Set X)
    (hcov : ∀ x : X, ∃ j, x ∈ r j)
    (hdir : ∀ (x : X) j k, x ∈ r j → x ∈ r k → ∃ l, l ≤ j ∧ l ≤ k ∧ x ∈ r l)
    (y : X) (S : Finset J) (hS : ∀ j ∈ S, y ∈ r j) : ∃ l, y ∈ r l ∧ ∀ j ∈ S, l ≤ j := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨j, hj⟩ := hcov y; exact ⟨j, hj, by simp⟩
  | insert a S _ ih =>
    obtain ⟨l, hl, hb⟩ := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    obtain ⟨m, hma, hml, hm⟩ := hdir y a l (hS a (Finset.mem_insert_self _ _)) hl
    refine ⟨m, hm, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hma
    · exact hml.trans (hb j hj)
end UpperTheory.Cb.ConeDifferentials
