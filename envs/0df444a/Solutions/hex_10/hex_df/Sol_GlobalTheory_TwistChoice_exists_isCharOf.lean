-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_isCharOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:38:11.420803+00:00
-- url     : https://prove2.me/submissions/77672901-f5af-45d4-9440-c59ce21d4201

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_8b.hex_aa.Thm_Formalism_MainNotions_twistedAt_conj
import Theorems.hex_39.hex_66.Thm_GlobalTheory_TwistChoice_exists_hasReading
import Theorems.hex_cf.hex_f1.Thm_GlobalTheory_TwistChoice_exists_orbitRep
import Theorems.hex_c5.hex_01.Thm_GlobalTheory_TwistChoice_star_root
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
variable {D : D7}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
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
theorem solution (hG : IsGalois ℚ ↥D.LL0) {I : TwIn D} {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : GoodData I t sd) (hv : ∀ w, ValuesIn (t w)) : ∃ ψ₀, IsCharOf t sd ψ₀ := by
  have h1 : ∀ w, ∃ ψ : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ,
      (∀ hw : TwistedAt D w, HasReading (t ⟨w, hw⟩) (sd w) w ψ) ∧ (¬ TwistedAt D w → ψ = 1) := fun w => by
    by_cases hw : TwistedAt D w
    · obtain ⟨ψ, hψ⟩ := exists_hasReading (h ⟨w, hw⟩).1 (hv _)
      exact ⟨ψ, fun _ => hψ, fun h => absurd hw h⟩
    · exact ⟨1, fun h => absurd h hw, fun _ => rfl⟩
  choose ψ hψ hψ' using h1
  obtain ⟨o, ho⟩ := exists_orbitRep (D := D)
  refine ⟨fun w => ψ (o w), fun w => by simp only [(ho w).2], fun w hw => hψ' _ ?_, fun w => ?_⟩
  · rcases (ho w).1 with h2 | h2 <;> rw [h2]
    · exact hw
    · rwa [twistedAt_conj]
  · show HasReading (t w) (sd w.1) w.1 (ψ (o w.1))
    by_cases h2 : o w.1 = w.1
    · rw [h2]; exact hψ w.1 w.2
    · have h3 := (ho w.1).1.resolve_left h2
      have h4 : HasReading (t w.conj) (!sd (D.what₂.places.conj w.1)) (D.what₂.places.conj (D.what₂.places.conj w.1))
        (ψ (D.what₂.places.conj w.1)) := (hψ _ w.conj.2).conj hG
      rw [(h w).2.1, (h w).2.2.1 (h3 ▸ h2), Bool.not_not, D.what₂.places.conj_conj] at h4
      rwa [h3]
