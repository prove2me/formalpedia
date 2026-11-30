-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_tsum_bound_8d77293718a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:27.408542+00:00
-- url     : https://prove2.me/submissions/92cb6aeb-271b-49bd-b148-2a7d253a3897

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
import Theorems.hex_46.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restCoeffBound_nonneg_98b6c1076d4c
import Theorems.hex_f1.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (p : ℕ) (hp : p.Prime) (φ : Equiv.Perm (Emb d))
    (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) (hk : 2 ≤ k) :
    Summable (restSeries d p φ Q τ k) ∧
      |∑' n : ℕ, restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * (2 * ((p : ℝ) ^ 2)⁻¹) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((p : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← hr]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [hr]
    calc ((p : ℝ) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ ≤ 1 / 2 := by norm_num
  have hM := restCoeffBound_nonneg d Q τ k
  have hb : ∀ n : ℕ, |restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * (r * r ^ n) := by
    intro n
    rw [← pow_succ', hr]
    exact restSeries_abs_le d p hp.one_lt.le φ Q τ k hk n
  have hg : Summable (fun n : ℕ => restCoeffBound d Q τ k * (r * r ^ n)) :=
    ((summable_geometric_of_lt_one hr0 (by linarith)).mul_left r).mul_left _
  have hs : Summable (restSeries d p φ Q τ k) :=
    Summable.of_norm_bounded hg (fun n => by rw [Real.norm_eq_abs]; exact hb n)
  have habs : Summable (fun n : ℕ => |restSeries d p φ Q τ k n|) :=
    Summable.of_norm_bounded hg (fun n => by rw [Real.norm_eq_abs, abs_abs]; exact hb n)
  refine ⟨hs, ?_⟩
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc |∑' n : ℕ, restSeries d p φ Q τ k n|
      ≤ ∑' n : ℕ, |restSeries d p φ Q τ k n| := by
        have := norm_tsum_le_tsum_norm (f := restSeries d p φ Q τ k)
          (by simpa only [Real.norm_eq_abs] using habs)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' n : ℕ, restCoeffBound d Q τ k * (r * r ^ n) := Summable.tsum_le_tsum hb habs hg
    _ = restCoeffBound d Q τ k * (r * (1 - r)⁻¹) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
    _ ≤ restCoeffBound d Q τ k * (2 * r) := by
        apply mul_le_mul_of_nonneg_left _ hM
        calc r * (1 - r)⁻¹ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv hr0
          _ = 2 * r := mul_comm _ _
end GroundTheory.Heights₂.Heights.TheoremB
