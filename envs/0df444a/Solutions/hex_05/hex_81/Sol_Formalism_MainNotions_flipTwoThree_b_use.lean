-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:46.749884+00:00
-- url     : https://prove2.me/submissions/7d4b06ce-842e-4e89-8c6c-3849cfec1bb3

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_f5.hex_67.Thm_Formalism_MainNotions_flipTwoThree_b_Z3bd_le
import Theorems.hex_be.hex_51.Thm_Formalism_HermitianLattices_TraceIntegrality_third_zeta_application


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution : ∀ C₀ c : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (TT : Finset ι) (n : ℕ)
    (lam : ι → Fin (n + 1) → ℤ) (sg : ι → Fin n → ℤ) (A bt : ι → ℝ)
    (b' L logT eta S mt logP : ℝ),
    1 ≤ L → 0 ≤ logT → 0 ≤ b' → 0 ≤ eta → 0 ≤ S → 0 ≤ mt →
    (∀ ρ, Formalism.LogVandermondeBounds.flipTwoThree.Interlace (lam ρ) (sg ρ)) → (∀ ρ, Real.log (Wnum (lam ρ) : ℝ) ≤ C₀ * L) →
    (∀ ρ ∈ TT, bt ρ ≤ 2 * b') →
    (∀ ρ ∈ TT, (B0 (lam ρ) (sg ρ) : ℝ) ≤ bt ρ + eta + S) →
    (∀ ρ, ρ ∉ TT → (B0 (lam ρ) (sg ρ) : ℝ) ≤ eta + S) →
    (∀ ρ, ∃ X : Finset (Fin n), X.card ≤ 3 ∧ ((∑ i ∈ Xᶜ, len (lam ρ) i : ℤ) : ℝ) ≤ eta + S) →
    (∀ ρ ∈ TT, A ρ - bt ρ - C₀ * (S + eta + mt) ≤ (degZ (lam ρ) (sg ρ) : ℝ)) →
    (∀ ρ, ρ ∉ TT → -(S + eta) - C₀ * mt ≤ (degZ (lam ρ) (sg ρ) : ℝ)) →
    logP ≤ ∑ ρ, Z3bd c (lam ρ) (sg ρ) logT →
    logP ≤ -(∑ ρ ∈ TT, A ρ) * logT + C * TT.card * b' * (logT + ((n : ℝ) + 1) * L)
        + C * Fintype.card ι * (eta + 3 * S + mt) * (logT + ((n : ℝ) + 1) * L)
        + C * Fintype.card ι * ((n : ℝ) + 1) ^ 2 * L := by
  intro C₀ c hC₀
  obtain ⟨C1, hC1⟩ := Formalism.HermitianLattices.TraceIntegrality.third_zeta_application C₀ hC₀
  set K := max c 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨K * max C1 0, mul_nonneg (by linarith) (le_max_right _ _), ?_⟩
  intro ι _ _ TT n lam sg A bt b' L logT eta S mt logP hL hT hb he hS hmt hI hW hbt hB1 hB2 hX hd1 hd2 hP
  have u1 := hC1 ι TT n lam sg A bt b' L logT eta S mt _ hL hT hb he hS hmt hI hW hbt hB1 hB2 hX hd1 hd2 le_rfl
  have u0 := hC1 ι TT n lam sg A bt b' L 0 eta S mt _ hL le_rfl hb he hS hmt hI hW hbt hB1 hB2 hX hd1 hd2 le_rfl
  have hsum : ∑ ρ, Z3bd c (lam ρ) (sg ρ) logT ≤
      ∑ ρ, MeanSquareTwistBound (lam ρ) (sg ρ) logT + (K - 1) * ∑ ρ, MeanSquareTwistBound (lam ρ) (sg ρ) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ρ _ => b_Z3bd_le c _ _ _ (hI ρ)
  set M := max C1 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM1 : C1 ≤ M := le_max_left _ _
  have hn : (0 : ℝ) ≤ ((n : ℝ) + 1) * L := by positivity
  set e1 := (TT.card : ℝ) * b' * (logT + ((n : ℝ) + 1) * L) with he1
  set e2 := (Fintype.card ι : ℝ) * (eta + 3 * S + mt) * (logT + ((n : ℝ) + 1) * L) with he2
  set e3 := (Fintype.card ι : ℝ) * ((n : ℝ) + 1) ^ 2 * L with he3
  set z1 := (TT.card : ℝ) * b' * (0 + ((n : ℝ) + 1) * L) with hz1
  set z2 := (Fintype.card ι : ℝ) * (eta + 3 * S + mt) * (0 + ((n : ℝ) + 1) * L) with hz2
  have p1 : 0 ≤ e1 := by positivity
  have p2 : 0 ≤ e2 := by positivity
  have p3 : 0 ≤ e3 := by positivity
  have q1 : 0 ≤ z1 := by positivity
  have q2 : 0 ≤ z2 := by positivity
  have r1 : z1 ≤ e1 := by
    rw [hz1, he1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r2 : z2 ≤ e2 := by
    rw [hz2, he2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have v1 : ∑ ρ, MeanSquareTwistBound (lam ρ) (sg ρ) logT ≤ -(∑ ρ ∈ TT, A ρ) * logT + M * (e1 + e2 + e3) := by
    have : C1 * (e1 + e2 + e3) ≤ M * (e1 + e2 + e3) := mul_le_mul_of_nonneg_right hM1 (by linarith)
    calc _ ≤ _ := u1
      _ = -(∑ ρ ∈ TT, A ρ) * logT + C1 * (e1 + e2 + e3) := by rw [he1, he2, he3]; ring
      _ ≤ _ := by linarith
  have v0 : ∑ ρ, MeanSquareTwistBound (lam ρ) (sg ρ) 0 ≤ M * (e1 + e2 + e3) := by
    have h1 : C1 * (z1 + z2 + e3) ≤ M * (z1 + z2 + e3) := mul_le_mul_of_nonneg_right hM1 (by linarith)
    have h2 : M * (z1 + z2 + e3) ≤ M * (e1 + e2 + e3) := mul_le_mul_of_nonneg_left (by linarith) hM0
    calc _ ≤ _ := u0
      _ = C1 * (z1 + z2 + e3) := by rw [hz1, hz2, he3]; ring
      _ ≤ _ := by linarith
  have v2 : (K - 1) * ∑ ρ, MeanSquareTwistBound (lam ρ) (sg ρ) 0 ≤ (K - 1) * (M * (e1 + e2 + e3)) :=
    mul_le_mul_of_nonneg_left v0 (by linarith)
  calc logP ≤ _ := hP
    _ ≤ _ := hsum
    _ ≤ -(∑ ρ ∈ TT, A ρ) * logT + M * (e1 + e2 + e3) + (K - 1) * (M * (e1 + e2 + e3)) := by linarith
    _ = _ := by rw [he1, he2, he3]; ring
end Formalism.MainNotions.flipTwoThree
