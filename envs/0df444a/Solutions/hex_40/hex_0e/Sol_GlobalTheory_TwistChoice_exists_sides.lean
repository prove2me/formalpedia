-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_sides
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:25:14.632809+00:00
-- url     : https://prove2.me/submissions/bb434c3d-90c8-4a4a-a56c-b406e5d0b936

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_cf.hex_f1.Thm_GlobalTheory_TwistChoice_exists_orbitRep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
theorem solution (hG : IsGalois ℚ ↥D.LL0) (t : TwPl D → TwPack D) (h : ∀ w, ∃ b, ReadsAt (t w).1 b w.1)
    (hc : ∀ w : TwPl D, t w.conj = t w) : ∃ sd, SidesOk t sd := by
  classical
  have h1 : ∀ w, ∃ b, ∀ hw : TwistedAt D w, ReadsAt (t ⟨w, hw⟩).1 b w := fun w => by
    by_cases hw : TwistedAt D w
    · obtain ⟨b, hb⟩ := h ⟨w, hw⟩
      exact ⟨b, fun _ => hb⟩
    · exact ⟨true, fun h => absurd h hw⟩
  choose s hs using h1
  obtain ⟨o, ho⟩ := exists_orbitRep (D := D)
  refine ⟨fun w => if o w = w then s w else !s (D.what₂.places.conj w), fun w => ⟨?_, hc w, fun hne => ?_⟩⟩
  · by_cases h2 : o w.1 = w.1
    · simpa only [h2, if_true] using hs w.1 w.2
    · have h3 : ReadsAt (t w.conj).1 (!s (D.what₂.places.conj w.1)) (D.what₂.places.conj (D.what₂.places.conj w.1)) :=
        (hs _ w.conj.2).conj hG
      rw [D.what₂.places.conj_conj, hc w] at h3
      simpa only [h2, if_false] using h3
  · simp only [(ho w.1).2, D.what₂.places.conj_conj]
    rcases (ho w.1).1 with h | h
    · rw [if_neg (by rw [h]; exact hne.symm), if_pos h]
    · rw [if_pos h, if_neg (by rw [h]; exact hne), Bool.not_not]
