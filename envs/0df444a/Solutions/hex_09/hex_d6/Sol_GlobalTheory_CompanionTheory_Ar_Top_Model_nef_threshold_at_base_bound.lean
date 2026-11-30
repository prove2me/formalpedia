-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.nef_threshold_at_base_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:42.701989+00:00
-- url     : https://prove2.me/submissions/43132005-d384-4a54-aa31-b687fd72b1ee

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution [Nonempty Ψ] {j : ℕ} (hN : 1 ≤ N) {u : Wt Ψ N} {g : ℝ} (h : WeightHyp j u g) :
    NefThreshold j (bigB0 u g) u := by
  obtain ⟨hg, -, hgap, -⟩ := h
  intro τ
  have hf : (1 : ℝ) ≤ Fintype.card Ψ := by exact_mod_cast Fintype.card_pos
  have hn : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hu := norm_nonneg u
  obtain ⟨f, hf0⟩ : ∃ f : ℝ, f = (Fintype.card Ψ : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn0⟩ : ∃ n : ℝ, n = (N : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hf0] at hf ⊢
  rw [← hn0] at hn
  have hfn : 1 ≤ f * n := one_le_mul_of_one_le_of_one_le hf hn
  have e : (bigB0 u g - 2) * g = 4 * (f * n) * g + 4 * (f * n) * ‖u‖ - 2 * g := by
    simp only [bigB0, ← hf0, ← hn0]; field_simp
  have hb : 0 ≤ bigB0 u g - 2 := by
    have : 0 ≤ (bigB0 u g - 2) * g := by rw [e]; nlinarith [mul_nonneg (by linarith : 0 ≤ f * n) hu]
    exact nonneg_of_mul_nonneg_left this hg
  have h1 : 4 * f * ‖u‖ ≤ (bigB0 u g - 2) * g := by
    rw [e]
    have : f * ‖u‖ ≤ f * n * ‖u‖ := by
      apply mul_le_mul_of_nonneg_right _ hu; nlinarith
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left (hgap τ) hb)
end GlobalTheory.CompanionTheory.Ar.Top.Model
