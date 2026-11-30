-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:51:49.628205+00:00
-- url     : https://prove2.me/submissions/4747c1f1-fd8f-4f1c-b38a-f8ef8c5bf8c0

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution {S X Y Z : Type*} [CommRing S] (g : X → Z) (f : Y → Z) (D : Submodule S (X →₀ S))
    (h1 : ∀ a, (∃ u, f u = g a) → Finsupp.single a 1 ∈ D)
    (h2 : ∀ a b, g a = g b → Finsupp.single a 1 - Finsupp.single b 1 ∈ D)
    (x : X →₀ S) (y : Y →₀ S) (h : Finsupp.mapDomain g x = Finsupp.mapDomain f y) : x ∈ D := by
  classical
  let v : Z → (X →₀ S) ⧸ D := fun z =>
    if hz : (∃ a, g a = z) ∧ ¬ ∃ u, f u = z then D.mkQ (Finsupp.single hz.1.choose 1) else 0
  let θ := Finsupp.linearCombination S v
  have hv : ∀ a, v (g a) = D.mkQ (Finsupp.single a 1) := by
    intro a
    simp only [v]
    split_ifs with hz
    · have hc := hz.1.choose_spec
      rw [eq_comm, ← sub_eq_zero, ← LinearMap.map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h2 _ _ hc.symm
    · have : ∃ u, f u = g a := by
        by_contra hn
        exact hz ⟨⟨a, rfl⟩, hn⟩
      rw [eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h1 a this
  have hx : ∀ x' : X →₀ S, θ (Finsupp.mapDomain g x') = D.mkQ x' := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [Finsupp.mapDomain_add, map_add, hp, hq, map_add]
    | single a r =>
      rw [Finsupp.mapDomain_single]
      simp only [θ, Finsupp.linearCombination_single, hv]
      rw [← LinearMap.map_smul, Finsupp.smul_single_one]
  have hy : ∀ y' : Y →₀ S, θ (Finsupp.mapDomain f y') = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [Finsupp.mapDomain_add, map_add, hp, hq, add_zero]
    | single u r =>
      rw [Finsupp.mapDomain_single]
      simp only [θ, Finsupp.linearCombination_single, v]
      rw [dif_neg (fun hz => hz.2 ⟨u, rfl⟩), smul_zero]
  have : D.mkQ x = 0 := by rw [← hx, h, hy]
  simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using this
end LateralTheory.E.LeafFreeLocPf
