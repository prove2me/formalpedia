-- Prove2me | solution 1 for GlobalTheory.LagrFrame.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:18.373964+00:00
-- url     : https://prove2.me/submissions/faa8e6b1-ade4-48c5-89b2-b791a78c0357

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_b3.hex_3c.Thm_GlobalTheory_LagrFrame_le_card
import Theorems.hex_3a.hex_c9.Thm_GlobalTheory_LagrFrame_exists_extend
import Theorems.hex_41.hex_d0.Thm_GlobalTheory_LagrFrame_exists_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution : ∀ {k : Type} [Field k] {κ : Type} [Fintype κ] (U : Submodule k ((κ → k) × (κ → k))),
    (∀ u ∈ U, ∀ u' ∈ U, u.1 ⬝ᵥ u'.2 - u'.1 ⬝ᵥ u.2 = 0) →
    ∃ (n : ℕ) (wT wM : (Fin n → k) →ₗ[k] (κ → k) × (κ → k)) (I : Finset (Fin n)),
      (∀ Y Y', (wT Y).1 ⬝ᵥ (wT Y').2 - (wT Y').1 ⬝ᵥ (wT Y).2 = 0) ∧
      (∀ z z', (wM z).1 ⬝ᵥ (wM z').2 - (wM z').1 ⬝ᵥ (wM z).2 = 0) ∧
      (∀ Y z, (wT Y).1 ⬝ᵥ (wM z).2 - (wM z).1 ⬝ᵥ (wT Y).2 = Y ⬝ᵥ z) ∧
      (∀ w, ∃ Y z, wT Y + wM z = w) ∧
      (∀ u, u ∈ U ↔ ∃ z : Fin n → k, (∀ i ∉ I, z i = 0) ∧ wM z = u) := by
  intro k _ κ _ U hU
  classical
  let bU := Module.finBasis k U
  let g : Fin (Module.finrank k U) → (κ → k) × (κ → k) := fun i => (bU i : (κ → k) × (κ → k))
  have hg : LinearIndependent k g := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hgi : Iso g := fun i j => hU _ (bU i).2 _ (bU j).2
  have hr : Module.finrank k U ≤ Fintype.card κ := le_card g hg hgi
  obtain ⟨f, hf, hfi, hfg⟩ := exists_extend (Fintype.card κ - Module.finrank k U) _ g hg hgi
    (by omega)
  obtain ⟨e, he, hef⟩ := exists_dual f hf hfi
  have hT : ∀ Y Y', form (Fintype.linearCombination k e Y) (Fintype.linearCombination k e Y') = 0 := by
    intro Y Y'
    simp [Fintype.linearCombination_apply, map_sum, map_smul, he]
  have hM : ∀ z z', form (Fintype.linearCombination k f z) (Fintype.linearCombination k f z') = 0 := by
    intro z z'
    have hf' : ∀ a b, form (f a) (f b) = 0 := hfi
    simp [Fintype.linearCombination_apply, map_sum, map_smul, hf']
  have hTM : ∀ Y z, form (Fintype.linearCombination k e Y) (Fintype.linearCombination k f z)
      = Y ⬝ᵥ z := by
    intro Y z
    simp [Fintype.linearCombination_apply, map_sum, map_smul, hef, dotProduct, mul_comm]
  refine ⟨Fintype.card κ, Fintype.linearCombination k e, Fintype.linearCombination k f,
    Finset.univ.filter (fun j : Fin (Fintype.card κ) => (j : ℕ) < Module.finrank k U),
    hT, hM, hTM, ?_, ?_⟩
  · have hinj : Function.Injective
        ((Fintype.linearCombination k e).coprod (Fintype.linearCombination k f)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨Y, z⟩ h0
      rw [LinearMap.coprod_apply] at h0
      have hY : ∀ j, Y j = 0 := fun j => by
        have := congrArg (fun w => form w (Fintype.linearCombination k f (Pi.single j 1))) h0
        simpa only [map_add, LinearMap.add_apply, hTM, hM, map_zero, LinearMap.zero_apply,
          add_zero, dotProduct_single, mul_one] using this
      have hz : ∀ j, z j = 0 := fun j => by
        have := congrArg (fun w => form (Fintype.linearCombination k e (Pi.single j 1)) w) h0
        simpa only [map_add, hTM, hT, map_zero, zero_add, single_dotProduct, one_mul] using this
      ext j <;> simp [hY, hz]
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card])).1 hinj
    intro w
    obtain ⟨⟨Y, z⟩, h⟩ := hsurj w
    exact ⟨Y, z, h⟩
  · intro u
    constructor
    · intro hu
      let cc := bU.repr ⟨u, hu⟩
      refine ⟨fun j => if h : (j : ℕ) < Module.finrank k U then cc ⟨j, h⟩ else 0, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · have hsum : ∑ i, cc i • g i = u := by
          calc ∑ i, cc i • g i = ((∑ i, cc i • bU i : U) : (κ → k) × (κ → k)) := by
                simp only [Submodule.coe_sum, Submodule.coe_smul, g]
            _ = u := by rw [bU.sum_repr]
        rw [Fintype.linearCombination_apply, ← hsum]
        symm
        refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ ?_ ?_
        · intro b hb
          have : ¬ (b : ℕ) < Module.finrank k U := by
            intro hlt; exact hb ⟨⟨b, hlt⟩, rfl⟩
          simp [this]
        · intro a
          have := hfg a
          simp only [Fin.val_castLE, Fin.is_lt, dite_true]
          congr 1
          exact this.symm
    · rintro ⟨z, hz, rfl⟩
      rw [Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : (j : ℕ) < Module.finrank k U
      · have := hfg ⟨j, h⟩
        simp only [Fin.eta] at this
        rw [this]
        exact U.smul_mem _ (bU _).2
      · rw [hz j (by simp [h]), zero_smul]
        exact U.zero_mem
end GlobalTheory.LagrFrame
