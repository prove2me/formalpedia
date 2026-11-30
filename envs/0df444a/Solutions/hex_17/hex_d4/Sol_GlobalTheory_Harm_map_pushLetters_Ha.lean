-- Prove2me | solution 1 for GlobalTheory.Harm.map_pushLetters_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:35.939204+00:00
-- url     : https://prove2.me/submissions/9d9ace97-28a5-45bd-9955-c36244709b85

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_Harm_mem_Ha
import Theorems.hex_4f.hex_99.Thm_GlobalTheory_Harm_map_pushLetters_symO
import Theorems.hex_91.hex_8e.Thm_GlobalTheory_Harm_pushLetters_mem_rowHighest_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution {γ : GL (Fin n) E}
    (hγ : ∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y)
    (Λ : Submodule (𝓞 E) (Fin n → E)) :
    (Ha τ c c' Λ).map ((pushLetters p q τ γ.val).toLinearMap.restrictScalars (𝓞 K)) =
      Ha τ c c' (Λ.map (γ.val.mulVecLin.restrictScalars (𝓞 E))) := by
  ext Q
  rw [mem_Ha, ← map_pushLetters_symO]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(pushLetters_mem_rowHighest_iff τ hγ).2 hP.1, P, hP.2, rfl⟩
  · rintro ⟨hQ, P, hP, rfl⟩
    exact ⟨P, ⟨(pushLetters_mem_rowHighest_iff τ hγ).1 hQ, hP⟩, rfl⟩
end GlobalTheory.Harm
