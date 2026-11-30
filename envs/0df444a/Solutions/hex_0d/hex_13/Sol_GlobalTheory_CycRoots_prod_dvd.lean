-- Prove2me | solution 1 for GlobalTheory.CycRoots.prod_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:33.637796+00:00
-- url     : https://prove2.me/submissions/47f260eb-e2a7-4837-90fd-77765f79c8e7

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_CycRoots_ev_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution {O ι : Type} [CommRing O] [IsDomain O] (x : ι → O) (ev : ι → (O⟦X⟧ →ₐ[O] O))
    (hx : ∀ i, ev i X = x i) (h : ∀ i f, X - C (x i) ∣ f - C (ev i f)) (hinj : Function.Injective x)
    (s : Finset ι) (f : O⟦X⟧) (hf : ∀ i ∈ s, ev i f = 0) : ∏ i ∈ s, (X - C (x i)) ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i f
    rw [hf i (Finset.mem_insert_self _ _), map_zero, sub_zero] at h1
    obtain ⟨g, rfl⟩ := h1
    rw [Finset.prod_insert hi]
    refine mul_dvd_mul_left _ (ih g fun j hj => ?_)
    have h2 := hf j (Finset.mem_insert_of_mem hj)
    rw [map_mul, map_sub, hx, ev_C] at h2
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => hi ?_
    rwa [← hinj (sub_eq_zero.1 h3)]
end GlobalTheory.CycRoots
