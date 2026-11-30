-- Prove2me | solution 1 for GlobalTheory.Harm.span_range_single_eq_pi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:39:10.365686+00:00
-- url     : https://prove2.me/submissions/2d1a61b7-91fe-418e-9cbf-72face35a1c5

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_17.hex_b4.Thm_GlobalTheory_Harm_mem_pi_one_iff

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
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.Harm
theorem _root_.solution :
    Submodule.span (𝓞 E) (Set.range fun k : Fin n => (Pi.single k 1 : Fin n → E)) =
      Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine mem_pi_one_iff.2 fun l => ?_
    by_cases h : l = k <;> simp [h, isIntegral_one, isIntegral_zero]
  · intro v hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun k _ => ?_
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (hv k trivial)
    have : (Pi.single k (v k) : Fin n → E) = y • (Pi.single k 1 : Fin n → E) := by
      rw [← Pi.single_smul', Algebra.smul_def, mul_one, hy]
    rw [this]
    exact Submodule.smul_mem _ y (Submodule.subset_span ⟨k, rfl⟩)
end GlobalTheory.Harm
