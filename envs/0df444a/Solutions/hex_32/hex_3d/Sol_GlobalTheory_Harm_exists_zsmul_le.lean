-- Prove2me | solution 1 for GlobalTheory.Harm.exists_zsmul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:22:15.636258+00:00
-- url     : https://prove2.me/submissions/48b2f022-8529-4092-91f3-cee9deb5ceaa

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_a8.hex_6f.Thm_GlobalTheory_Harm_exists_zsmul_mem_of_mem_span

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
omit [IsCMField E]
namespace GlobalTheory.Harm
theorem _root_.solution (hΛ : Λ.FG) (hΛ' : Submodule.span E (Λ' : Set (Fin n → E)) = ⊤) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ v ∈ Λ, N • v ∈ Λ' := by
  classical
  obtain ⟨s, rfl⟩ := hΛ
  choose N hN hN' using fun v => exists_zsmul_mem_of_mem_span (Λ := Λ') (v := v) (hΛ' ▸ trivial)
  refine ⟨∏ w ∈ s, N w, Finset.prod_ne_zero_iff.2 fun w _ => hN w, fun v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv => rw [← Finset.prod_erase_mul s N hv, mul_smul]; exact zsmul_mem (hN' v) _
  | zero => simp
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw
  | smul r v _ hv => rw [smul_comm]; exact Λ'.smul_mem r hv
end GlobalTheory.Harm
