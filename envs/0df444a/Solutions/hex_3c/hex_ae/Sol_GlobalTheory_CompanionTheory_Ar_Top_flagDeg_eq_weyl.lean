-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.flagDeg_eq_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:11.022184+00:00
-- url     : https://prove2.me/submissions/2a53d2cf-132e-48be-8c98-6956f0afd711

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Theorems.hex_ee.hex_c1.Thm_Formalism_DegreeFormula_flagDegFormula_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (lam : Wt Ψ N), flagDeg lam = ((dimFl Ψ N).factorial : ℝ) * ∏ τ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then (lam τ i - lam τ k) / ((k : ℝ) - (i : ℝ)) else 1) ∧ (RegDominant lam → 0 < flagDeg lam) ∧ (Dominant lam → 0 ≤ flagDeg lam) := by
  intro Ψ _ _ N lam
  have hf : flagDeg lam = ((dimFl Ψ N).factorial : ℝ) *
      ∏ τ, ∏ i : Fin N, ∏ k : Fin N,
        (if i < k then (lam τ i - lam τ k) / ((k : ℝ) - (i : ℝ)) else 1) :=
    Formalism.DegreeFormula.flagDegFormula_statement Ψ N lam
  have hD : (0 : ℝ) < ((dimFl Ψ N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hki : ∀ i k : Fin N, i < k → (0 : ℝ) < (k : ℝ) - (i : ℝ) := by
    intro i k h
    have h' : ((i : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast h
    exact sub_pos.mpr h'
  refine ⟨hf, fun hr => ?_, fun hd => ?_⟩
  · rw [hf]
    refine mul_pos hD (Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ =>
      Finset.prod_pos fun k _ => ?_)
    split_ifs with h
    · exact div_pos (sub_pos.mpr (hr τ i k h)) (hki i k h)
    · exact one_pos
  · rw [hf]
    refine mul_nonneg hD.le (Finset.prod_nonneg fun τ _ => Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun k _ => ?_)
    split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (hd τ i k h.le)) (hki i k h).le
    · exact zero_le_one
end GlobalTheory.CompanionTheory.Ar.Top
