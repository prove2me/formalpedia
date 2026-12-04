-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Model.exists_isClassReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:01.154615+00:00
-- url     : https://prove2.me/submissions/d382e17e-5c37-4fea-b7bb-0c4176cddff0

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution (J : Subgroup (GAf L n)) (T : Finset (GAf L n))
    (hT : ∀ g : GAf L n, ∃ t ∈ T, ∃ (γ : GQ L n) (κ : GAf L n), κ ∈ J ∧ g = (γ : GAf L n) * t * κ) :
    ∃ T', IsClassReps J T' := by
  classical
  let q : GAf L n → DoubleCoset.Quotient (GQ L n : Set (GAf L n)) J := DoubleCoset.mk _ _
  have key : ∀ g t : GAf L n, (∃ (γ : GQ L n) (κ : GAf L n), κ ∈ J ∧ g = (γ : GAf L n) * t * κ) ↔ q t = q g := by
    intro g t
    rw [DoubleCoset.eq]
    exact ⟨fun ⟨γ, κ, h, e⟩ => ⟨γ, γ.2, κ, h, e⟩, fun ⟨γ, hγ, κ, h, e⟩ => ⟨⟨γ, hγ⟩, κ, h, e⟩⟩
  have hout : ∀ c, q (Quotient.out c) = c := fun c => Quotient.out_eq c
  refine ⟨T.image fun t => (q t).out, fun g => ⟨(q g).out, ⟨?_, (key _ _).2 (hout _)⟩, ?_⟩⟩
  · obtain ⟨t, ht, h⟩ := hT g
    exact Finset.mem_image.2 ⟨t, ht, by rw [(key _ _).1 h]⟩
  · rintro y ⟨hy, h⟩
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    rw [← (key _ _).1 h, hout]
end GlobalTheory.CoefDuty.Model
