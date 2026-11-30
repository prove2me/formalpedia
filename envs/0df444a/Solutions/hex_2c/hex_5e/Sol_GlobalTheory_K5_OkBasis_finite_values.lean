-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.finite_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:13:18.834351+00:00
-- url     : https://prove2.me/submissions/d6f66d2f-2566-412c-aad1-ff97bf7606b6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Theorems.hex_8e.hex_dd.Thm_GlobalTheory_K5_OkBasis_eq_of_zpow_mul
import Theorems.hex_93.hex_8d.Thm_GlobalTheory_K5_OkBasis_val_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
variable [FiniteDimensional ℚ_[p] L]
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h0 : 0 < v (p : L)) (h1 : v (p : L) < 1) :
    {γ : ℝ≥0 | (∃ x, v x = γ) ∧ v (p : L) < γ ∧ γ ≤ 1}.Finite := by
  classical
  set S := {γ : ℝ≥0 | (∃ x, v x = γ) ∧ v (p : L) < γ ∧ γ ≤ 1}
  choose x hx using fun γ : S => γ.2.1
  have hli : LinearIndependent ℚ_[p] x := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_contra hgi
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (g i • x i)) ⟨i, hi⟩
    have hpos : ∀ k, g k ≠ 0 → 0 < v (g k • x k) := fun k hk => by
      rw [Algebra.smul_def, map_mul, hx]
      exact mul_pos ((Valuation.pos_iff v).2 (by simpa using hk)) (h0.trans k.2.2.1)
    have hj0 : 0 < v (g j • x j) := (hpos i hgi).trans_le (hmax i hi)
    have hsum : v (∑ i ∈ s, g i • x i) = v (g j • x j) := by
      refine v.map_sum_eq_of_lt hj fun k hk => ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
      refine lt_of_le_of_ne (hmax k hk.1) fun heq => hk.2 ?_
      have hgj : g j ≠ 0 := by rintro h; simp [h] at hj0
      have hgk : g k ≠ 0 := by rintro h; rw [← heq] at hj0; simp [h] at hj0
      obtain ⟨a, ha⟩ := val_rat v hφ hgj
      obtain ⟨b, hb⟩ := val_rat v hφ hgk
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ha, hb, hx, hx] at heq
      exact Subtype.ext (eq_of_zpow_mul h0 h1 k.2.2.1 k.2.2.2 j.2.2.1 j.2.2.2 heq)
    rw [hg, map_zero] at hsum
    exact hj0.ne hsum
  exact Set.finite_coe_iff.1 hli.finite
end GlobalTheory.K5.OkBasis
