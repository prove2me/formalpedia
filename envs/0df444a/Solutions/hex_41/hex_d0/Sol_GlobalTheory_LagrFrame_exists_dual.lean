-- Prove2me | solution 1 for GlobalTheory.LagrFrame.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:40.429529+00:00
-- url     : https://prove2.me/submissions/0cf5af9b-c1e5-49f7-9da3-d0d309b43e30

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_LagrFrame_form_self
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_LagrFrame_form_swap
import Theorems.hex_ca.hex_83.Thm_GlobalTheory_LagrFrame_pairMap_apply
import Theorems.hex_15.hex_56.Thm_GlobalTheory_LagrFrame_pairMap_surjective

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
theorem _root_.solution {n : ℕ} (f : Fin n → (κ → k) × (κ → k)) (hf : LinearIndependent k f)
    (hfi : Iso f) :
    ∃ e : Fin n → (κ → k) × (κ → k), (∀ i j, form (e i) (e j) = 0) ∧
      (∀ i j, form (e i) (f j) = if i = j then 1 else 0) := by
  classical
  have hs := pairMap_surjective f hf
  choose e0 he0 using fun i : Fin n => hs (fun j => if i = j then (1 : k) else 0)
  have h0 : ∀ i j, form (e0 i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [← pairMap_apply, he0 i]
  have hf' : ∀ a b, form (f a) (f b) = 0 := hfi
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin n → k,
      c = fun i a => if i < a then form (e0 i) (e0 a) else 0 := ⟨_, rfl⟩
  have hA : ∀ i w, form (e0 i + ∑ a, c i a • f a) w = form (e0 i) w + ∑ a, c i a * form (f a) w :=
    fun i w => by simp [map_add, map_sum, map_smul, LinearMap.sum_apply]
  have hB : ∀ j w, form w (e0 j + ∑ b, c j b • f b) = form w (e0 j) + ∑ b, c j b * form w (f b) :=
    fun j w => by simp [map_add, map_sum, map_smul]
  refine ⟨fun i => e0 i + ∑ a, c i a • f a, ?_, ?_⟩
  · intro i j
    have h1 : ∀ a, form (f a) (e0 j) = - if j = a then 1 else 0 := fun a => by rw [form_swap, h0]
    rw [hA]
    simp only [hB, h0, h1, hf', mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      mul_neg, Finset.sum_ite_eq, Finset.sum_neg_distrib, Finset.mem_univ, if_true]
    subst hc
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [form_self]
    · simp [h, h.not_gt, form_swap (e0 i) (e0 j)]
  · intro i j
    rw [hA]
    simp [h0, hf']
end GlobalTheory.LagrFrame
