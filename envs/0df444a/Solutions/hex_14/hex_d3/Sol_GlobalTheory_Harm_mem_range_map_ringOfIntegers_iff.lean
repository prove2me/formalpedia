-- Prove2me | solution 1 for GlobalTheory.Harm.mem_range_map_ringOfIntegers_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:48:40.684421+00:00
-- url     : https://prove2.me/submissions/5281e41a-e91d-4032-92e0-211f77dc6958

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous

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
namespace GlobalTheory.Harm
theorem _root_.solution {σ : Type*} {P : MvPolynomial σ K} :
    (∃ Q, MvPolynomial.map (algebraMap (𝓞 K) K) Q = P) ↔ ∀ m, IsIntegral ℤ (coeff m P) := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (coeff m Q).isIntegral_coe
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨_, h m⟩, ?_⟩
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
end GlobalTheory.Harm
