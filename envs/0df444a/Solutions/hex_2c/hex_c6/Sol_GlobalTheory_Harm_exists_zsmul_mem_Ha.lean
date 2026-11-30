-- Prove2me | solution 1 for GlobalTheory.Harm.exists_zsmul_mem_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:27.998562+00:00
-- url     : https://prove2.me/submissions/59a85df8-6f50-426e-934a-d83027c55aa1

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_af.hex_75.Thm_GlobalTheory_Harm_pow_zsmul_mem_Ha
import Theorems.hex_32.hex_3d.Thm_GlobalTheory_Harm_exists_zsmul_le
import Theorems.hex_d6.hex_a4.Thm_GlobalTheory_Harm_fg_pi_one
import Theorems.hex_68.hex_25.Thm_GlobalTheory_Harm_mem_symO_pi_one_iff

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
namespace GlobalTheory.Harm
theorem _root_.solution (hΛ : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hP : P ∈ rowHighest K c c') : ∃ N : ℤ, N ≠ 0 ∧ N • P ∈ Ha τ c c' Λ := by
  classical
  obtain ⟨N, hN, h⟩ := exists_zsmul_le (fg_pi_one (E := E)) hΛ
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨M, hM, hM'⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (P.support.image fun m => coeff m P)
  have h₀ : M • P ∈ Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) := by
    refine ⟨zsmul_mem hP M, (mem_symO_pi_one_iff τ).2 fun m => ?_⟩
    rw [coeff_smul]
    by_cases hm : m ∈ P.support
    · exact hM' _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.1 hm, smul_zero]; exact isIntegral_zero
  refine ⟨N ^ typeDegree c c' * M, mul_ne_zero (pow_ne_zero _ hN) hM, ?_⟩
  rw [mul_smul]
  exact pow_zsmul_mem_Ha τ h h₀
end GlobalTheory.Harm
