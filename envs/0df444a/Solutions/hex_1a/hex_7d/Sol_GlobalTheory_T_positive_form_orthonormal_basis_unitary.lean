-- Prove2me | solution 1 for GlobalTheory.T.positive_form_orthonormal_basis_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:08.747982+00:00
-- url     : https://prove2.me/submissions/ce03d2b9-cfa1-48f7-9b7b-202cd7b77584

import Mathlib
import Definitions.hex_3e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveFormOrthonormalBasisUnitary
import Mathlib
import Definitions.hex_1c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveFormOrthonormalBasisUnitaryStatement
import Theorems.hex_b7.hex_e3.Thm_GlobalTheory_hermitian_onb_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wt : Type) [AddCommGroup Wt] [Module ℂ Wt] (S : Submodule ℂ Wt) [FiniteDimensional ℂ S] (Bf : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ), (∀ x y, Bf y x = starRingEnd ℂ (Bf x y)) → (∀ x, x ≠ 0 → 0 < (Bf x x).re) → ∃ (m : ℕ) (b : Fin m → S), (∀ i j, Bf (b i) (b j) = if i = j then 1 else 0) ∧ Submodule.span ℂ (Set.range b) = ⊤ ∧ ∀ T : S →ₗ[ℂ] S, (∀ x y, Bf (T x) (T y) = Bf x y) → (∀ j, T (b j) = ∑ i, Bf (b i) (T (b j)) • b i) ∧ Matrix.of (fun i j => Bf (b i) (T (b j))) ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  first | exact @GlobalTheory.hermitian_onb_unitary | exact GlobalTheory.hermitian_onb_unitary | (intros; apply GlobalTheory.hermitian_onb_unitary <;> assumption)
end _root_.GlobalTheory.T
