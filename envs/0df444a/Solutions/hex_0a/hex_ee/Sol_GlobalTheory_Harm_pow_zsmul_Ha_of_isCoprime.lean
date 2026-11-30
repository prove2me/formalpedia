-- Prove2me | solution 1 for GlobalTheory.Harm.pow_zsmul_Ha_of_isCoprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:58:42.750068+00:00
-- url     : https://prove2.me/submissions/47c5abaa-8400-42cc-99c0-1799e1e08b94

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_af.hex_75.Thm_GlobalTheory_Harm_pow_zsmul_mem_Ha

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
variable [NumberField K]
variable [Fintype T]
omit [NumberField K]
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution {ℓ M : ℤ} (hM : IsCoprime M ℓ) (h : ∀ v ∈ Λ, M • v ∈ Λ')
    (h' : ∀ v ∈ Λ', M • v ∈ Λ) :
    IsCoprime (M ^ typeDegree c c') ℓ ∧
      (∀ P ∈ Ha τ c c' Λ, M ^ typeDegree c c' • P ∈ Ha τ c c' Λ') ∧
      ∀ P ∈ Ha τ c c' Λ', M ^ typeDegree c c' • P ∈ Ha τ c c' Λ := by
  refine ⟨hM.pow_left, fun P hP => ?_, fun P hP => ?_⟩
  · exact pow_zsmul_mem_Ha τ h hP
  · exact pow_zsmul_mem_Ha τ h' hP
end GlobalTheory.Harm
