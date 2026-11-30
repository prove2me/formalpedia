-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.restriction_cover_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:22.592952+00:00
-- url     : https://prove2.me/submissions/e3385d80-e170-4cc1-8c80-21ff6b2ffb82

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_b8.hex_fc.Thm_MajorityDepthThree_Exact_combine_restrictions
import Theorems.hex_56.hex_56.Thm_MajorityDepthThree_Exact_Cover_residual_transversals

set_option autoImplicit false

open scoped Classical

namespace MajorityDepthThree.Exact.ENGBAux

theorem engb_q_pos : 0 < q := by
  unfold q p
  have : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  positivity

theorem engb_p_pos : 0 < p := by
  unfold p
  exact Real.sqrt_pos.mpr (by norm_num)

theorem engb_one_feasible {α : Type} [DecidableEq α] (B : Family α) :
    CoverFeasible B q (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  intro S hS
  unfold contribution
  have hmem : S ∈ B.filter (fun U => U ⊆ S) := Finset.mem_filter.mpr ⟨hS, subset_refl _⟩
  have hnn : ∀ U ∈ B.filter (fun U => U ⊆ S), 0 ≤ (1 : ℝ) * q ^ (S.card - U.card) := by
    intro U _
    have := engb_q_pos
    positivity
  have := Finset.single_le_sum hnn hmem
  simpa using this

end MajorityDepthThree.Exact.ENGBAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGBAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) {k : ℕ} (ρ : Fin k → Restriction V) (coeff ω : Fin k → ℝ)
    (hcoeff : ∀ i, 0 ≤ coeff i)
    (hcov : ∀ S ∈ transversals V F,
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (ρ i) S),
        coeff i * q ^ (S ∩ (ρ i).neg).card)
    (hres : ∀ i, coverValue (transversals (V \ (ρ i).support) (restrictCNF F (ρ i))) r q ≤
        ω i * p ^ (V \ (ρ i).support).card) :
    coverValue (transversals V F) r q ≤
      (∑ i, coeff i * ω i * (1 / 2 : ℝ) ^ (ρ i).pos.card * q ^ (ρ i).neg.card) *
        p ^ V.card := by
  have hA : ∀ S ∈ transversals V F, S ⊆ V := by
    intro S hS
    unfold transversals at hS
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have key := (combine_restrictions V (transversals V F) hA k ρ coeff hcoeff hcov
    (fun _ => fun _ => (1 : ℝ)) (fun i => engb_one_feasible _)).2.2 ω (by
      intro i
      rw [Cover.residual_transversals V F hv (ρ i)]
      have hsub : (ρ i).support ⊆ V :=
        Finset.union_subset (ρ i).pos_sub (ρ i).neg_sub
      have := hres i
      rwa [Finset.card_sdiff_of_subset hsub] at this)
  obtain ⟨h1, h2⟩ := key
  rw [h2] at h1
  have hp : 0 < p ^ V.card := pow_pos engb_p_pos _
  rw [div_le_iff₀ hp] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]
