-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.repsG_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:45.80191+00:00
-- url     : https://prove2.me/submissions/38414bb0-85a9-4b33-9876-bc0219117a25

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {G : Type*} [AddCommGroup G]
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution (M N : AddSubgroup G) (h : M.relIndex N ≠ 0) :
    ∃ S : Finset G, IsRepsG M N S ∧ S.card = M.relIndex N := by
  classical
  have : (M.addSubgroupOf N).FiniteIndex := ⟨h⟩
  have : Finite (N ⧸ M.addSubgroupOf N) := AddSubgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (N ⧸ M.addSubgroupOf N)
  let f : (N ⧸ M.addSubgroupOf N) → G := fun q => ((Quotient.out q : N) : G)
  have hf : Function.Injective f := by
    intro q q' hq
    have : (Quotient.out q : N) = Quotient.out q' := Subtype.ext hq
    simpa using congrArg (fun x : N => (x : N ⧸ M.addSubgroupOf N)) this
  refine ⟨Finset.univ.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Quotient.out q : N).2
  · intro x hx y hy hxy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hy
    have : q = q' := by
      rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q']
      rw [QuotientAddGroup.eq]
      rw [AddSubgroup.mem_addSubgroupOf]
      have : -(f q) + f q' ∈ M := by
        have := M.neg_mem hxy
        simpa [neg_sub, sub_eq_neg_add] using this
      simpa [f] using this
    rw [this]
  · intro y hy
    refine ⟨f (QuotientAddGroup.mk (⟨y, hy⟩ : N)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have h1 := QuotientAddGroup.out_eq' (QuotientAddGroup.mk (⟨y, hy⟩ : N) : N ⧸ M.addSubgroupOf N)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
    convert h1 using 1
    simp only [f, AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
end Formalism.L2.PairingIndexBounds.Mv
