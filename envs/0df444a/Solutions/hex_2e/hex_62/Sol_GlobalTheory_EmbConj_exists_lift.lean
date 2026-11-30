-- Prove2me | solution 1 for GlobalTheory.EmbConj.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:06.395585+00:00
-- url     : https://prove2.me/submissions/2fb6dd7a-3d77-426f-bdcd-8f14fc1e5a56

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Theorems.hex_fe.hex_f6.Thm_GlobalTheory_EmbConj_apply_algebraMap
import Theorems.hex_18.hex_4f.Thm_GlobalTheory_EmbConj_isAlgebraic_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EmbConj
theorem _root_.solution {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ]
    (t : Λ →+* 𝓞_ℂ_[p]) : ∃ φ : Λ →+* PadicAlgCl p,
      (∀ x, algebraMap (PadicAlgCl p) ℂ_[p] (φ x) = ((t x : 𝓞_ℂ_[p]) : ℂ_[p])) ∧
      φ.comp (algebraMap ℤ_[p] Λ) = algebraMap ℤ_[p] (PadicAlgCl p) := by
  have hex : ∀ x : Λ, ∃ y : PadicAlgCl p,
      algebraMap (PadicAlgCl p) ℂ_[p] y = ((t x : 𝓞_ℂ_[p]) : ℂ_[p]) := fun x => by
    have h1 : IsIntegral (PadicAlgCl p) ((t x : 𝓞_ℂ_[p]) : ℂ_[p]) :=
      ((isAlgebraic_coe t x).tower_top (PadicAlgCl p)).isIntegral
    exact minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1))
  choose f hf using hex
  have hinj : Function.Injective (algebraMap (PadicAlgCl p) ℂ_[p]) :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf, ?_⟩
  · apply hinj; rw [hf]; simp
  · intro x y; apply hinj; rw [map_mul, hf, hf, hf]; simp
  · apply hinj; rw [hf]; simp
  · intro x y; apply hinj; rw [map_add, hf, hf, hf]; simp
  · ext a
    apply hinj
    exact (hf _).trans (apply_algebraMap t a)
end GlobalTheory.EmbConj
