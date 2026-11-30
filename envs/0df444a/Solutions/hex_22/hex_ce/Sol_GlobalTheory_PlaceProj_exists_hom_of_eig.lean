-- Prove2me | solution 1 for GlobalTheory.PlaceProj.exists_hom_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:50.831001+00:00
-- url     : https://prove2.me/submissions/3912e7a9-0caa-4a95-8d2c-602810a45c5d

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_41.hex_c4.Thm_GlobalTheory_PlaceProj_mulVec_ge
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : O →+* Matrix n n C} {a : ℕ → O} {M : Matrix n n C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution (hρ : ∀ x i j, V.Ge 0 (ρ x i j)) (χ : O → C) (v : n → C) (hv0 : v ≠ 0)
    (hv : ∀ x, ρ x *ᵥ v = χ x • v) : ∃ ψ : O →+* C, (∀ x, ψ x = χ x) ∧ ∀ x, V.Ge 0 (ψ x) := by
  have inj : ∀ {s t : C}, s • v = t • v → s = t := fun h => smul_left_injective C hv0 h
  have hone : χ 1 = 1 := inj (by rw [← hv, map_one, one_mulVec, one_smul])
  have hmul : ∀ x y, χ (x * y) = χ x * χ y := fun x y =>
    inj (by rw [← hv, map_mul, ← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, mul_comm])
  have hadd : ∀ x y, χ (x + y) = χ x + χ y := fun x y =>
    inj (by rw [← hv, map_add, add_mulVec, hv, hv, add_smul])
  refine ⟨RingHom.mk' ⟨⟨χ, hone⟩, hmul⟩ hadd, fun _ => rfl, fun x => ?_⟩
  show V.Ge 0 (χ x)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv0
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => V.v (v i)) ⟨i0, Finset.mem_univ _⟩
  have hne : V.v (v i) ≠ ⊤ := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, top_le_iff, V.v.top_iff] at this
    exact hi0 this
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  have h1 : V.Ge t ((ρ x *ᵥ v) i) :=
    mulVec_ge (hρ x) (fun j => by unfold VF.Ge; rw [ht]; exact hi j (Finset.mem_univ _)) i
  rw [hv] at h1
  unfold VF.Ge at h1 ⊢
  rw [Pi.smul_apply, smul_eq_mul, V.v.map_mul, ← ht] at h1
  induction hc : V.v (χ x) using WithTop.recTopCoe with
  | top => exact le_top
  | coe s =>
    rw [hc] at h1
    have h2 : t ≤ s + t := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ s := by linarith
    exact_mod_cast h3
end GlobalTheory.PlaceProj
