-- Prove2me | solution 1 for GlobalTheory.ArtinSpan.mul_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:48.857854+00:00
-- url     : https://prove2.me/submissions/03cc37e5-f022-4cd4-a909-21eccdf4f780

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}
namespace GlobalTheory.ArtinSpan
theorem _root_.solution (x : Fin N → Q) (j : Fin N) (k : ℕ) (hk : k ≤ (j : ℕ)) {a : Q}
    (ha : a ∈ artinSpan R x ((j : ℕ) + 1)) : a * x j ^ k ∈ artinSpan R x j := by
  classical
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨m, h1, h2, rfl⟩ := h
    refine Submodule.subset_span ⟨m + Pi.single j k, fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp [h2 i (Nat.lt_succ_self _), hk]
      · simp [hij, h1 i]
    · have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hi
      simp [hij, h2 i (by omega)]
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j] <;> simp +contextual
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
end GlobalTheory.ArtinSpan
