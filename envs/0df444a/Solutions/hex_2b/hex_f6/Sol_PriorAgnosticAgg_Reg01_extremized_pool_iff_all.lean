-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_extremized_pool_iff_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:36:29.121829+00:00
-- url     : https://prove2.me/submissions/bd5a5f76-5742-425e-876e-1f4dfb25c026

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_a9.hex_a0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_all
import Theorems.hex_35.hex_55.Thm_PriorAgnosticAgg_Reg01_extremized_pool_iff

universe u

namespace PriorAgnosticAgg

namespace R01All

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

end R01All

/-- **Two-expert classification of extremized pools, all exponents.** For every `k ≥ 0`, the
aggregator `A^k / (A^k + (1-A)^k)` (with `A = (x₁+x₂)/2`) attains the two-expert minimax value
`1/4` iff `k ≤ 2`. -/
theorem Reg01_extremized_pool_iff_all_aux :
    ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by
  intro k k0
  rcases le_total k (1 / 5) with h | h
  · refine ⟨fun _ => by linarith, fun _ => le_antisymm ?_ (R01All.reg01_ge.{u} _)⟩
    rw [← RegGen_antiextremized_pool_all.{u} k k0 (by linarith)]
    exact R01All.reg01_le_gen.{u} _
  · exact Reg01_extremized_pool_iff.{u} k h

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) :=
  Reg01_extremized_pool_iff_all_aux.{u}
