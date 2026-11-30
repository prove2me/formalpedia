-- Prove2me | solution 1 for GlobalTheory.ArtinSpan.artin_monomials_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:00:50.084651+00:00
-- url     : https://prove2.me/submissions/68d65eec-a286-4415-8790-c83c3052e9e6

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
import Theorems.hex_f8.hex_6c.Thm_GlobalTheory_ArtinSpan_adjoin_le_artinSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open MvPolynomial
namespace GlobalTheory.ArtinSpan
theorem _root_.solution : ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℝ), ∃ R ∈ Submodule.span ℝ {M : MvPolynomial (Fin N) ℝ | ∃ m : Fin N →₀ ℕ, (∀ i, m i ≤ (i : ℕ)) ∧ M = monomial m 1}, P - R ∈ Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) := by
  classical
  intro N P
  set I : Ideal (MvPolynomial (Fin N) ℝ) :=
    Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) with hI
  let π := Ideal.Quotient.mkₐ ℝ I
  let x : Fin N → MvPolynomial (Fin N) ℝ ⧸ I := fun l => π (MvPolynomial.X l)
  have hπ : π = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [x]
  have hes : ∀ k, 1 ≤ k → k ≤ N → (Finset.univ.val.map x).esymm k = 0 := by
    intro k h1 h2
    rw [← aeval_esymm_eq_multiset_esymm (Fin N) ℝ k x, ← hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, ⟨h1, h2⟩, rfl⟩)
  have hx : ∏ l, (Polynomial.X - Polynomial.C (x l)) = Polynomial.X ^ N := by
    have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map x)
    rw [Multiset.map_map] at h
    refine Eq.trans h ?_
    rw [Finset.sum_eq_single 0]
    · simp [Multiset.esymm]
    · intro k hk hk0
      rw [hes k (by omega) (by simpa [Nat.lt_succ_iff] using hk)]
      simp
    · simp
  have hP : π P ∈ artinSpan ℝ x 0 := by
    apply adjoin_le_artinSpan x hx 0 (Nat.zero_le _)
    have : x '' {l | 0 ≤ (l : ℕ)} = Set.range x := by simp
    rw [this, Algebra.adjoin_range_eq_range_aeval, hπ]
    exact ⟨P, rfl⟩
  have hle : artinSpan ℝ x 0 ≤ (Submodule.span ℝ {M : MvPolynomial (Fin N) ℝ |
      ∃ m : Fin N →₀ ℕ, (∀ i, m i ≤ (i : ℕ)) ∧ M = monomial m 1}).map π.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, h1, -, rfl⟩
    refine ⟨monomial (Finsupp.equivFunOnFinite.symm m) 1,
      Submodule.subset_span ⟨_, fun i => by simpa using h1 i, rfl⟩, ?_⟩
    rw [AlgHom.toLinearMap_apply, hπ, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp)]
    simp
  obtain ⟨S, hS, hSP⟩ := hle hP
  exact ⟨S, hS, Ideal.Quotient.eq.1 hSP.symm⟩
end GlobalTheory.ArtinSpan
