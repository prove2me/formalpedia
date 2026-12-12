-- Prove2me | Definitions.hex_84.hex_75.Def_MTightCornerChenWeightedJoin
-- name    : MTightCornerChenWeightedJoin
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:33:34.965292+00:00
-- url     : https://prove2.me/theorems/84757fae-c626-5fa0-9620-dc5c0787d0de
-- title:
--   Matroid prophet module Submission.TightCorner.ChenWeightedJoin
-- statement:
--   Module `Submission.TightCorner.ChenWeightedJoin` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenWeightedJoin.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Definitions.hex_b8.hex_73.Def_MOAIProbabilityMatroidProphetWeightedAccounting
import Mathlib.Tactic.LinearCombination

/-! Chen (27)–(29), first with H fixed. The rank hypothesis is only for
large groups; the omitted Y mass and the constant charge are both paid for
by a single geometric bound at the maximum positive nonloop weight. -/

namespace TightCorner
open Finset OAI.MatroidProphet

noncomputable def chenLargeLevels (L : Finset ℤ) (size : ℤ → ℕ) : Finset ℤ :=
  L.filter (fun i => kappa ≤ size i)

/-- Conditional on H, specialize the weighted group-rank lower bound without
charging the full Y mass of the omitted small groups. -/
theorem chen_weighted_rank_join (L : Finset ℤ) (size y : ℤ → ℕ) (rank : ℤ → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (hmax : ∀ i ∈ L, (B : ℝ) ^ i ≤ m)
    (hy : ∀ i ∈ L, y i ≤ size i)
    (h27 : ∀ i ∈ chenLargeLevels L size,
      (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * (y i : ℝ) -
        ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * (size i : ℝ) -
        ((K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ))) *
          (∑ j ∈ L with i < j, (size j : ℝ)) - (a0 : ℝ)) ≤ rank i) :
    (boost : ℝ) / (K : ℝ) *
      ((((B : ℝ) - 1) / B) * ((gamma : ℝ) * (∑ i ∈ L, (B : ℝ) ^ i * (y i : ℝ)) -
        (loss B : ℝ) * (∑ i ∈ L, (B : ℝ) ^ i * (size i : ℝ))) -
        ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) * m) ≤
      (((B : ℝ) - 1) / B) * ∑ i ∈ chenLargeLevels L size, (B : ℝ) ^ i * rank i := by
  classical
  let A := chenLargeLevels L size
  let C := L.filter (fun i => ¬ kappa ≤ size i)
  let powB := fun i : ℤ => (B : ℝ) ^ i
  let β := ((B : ℝ) - 1) / B
  let τ := (boost : ℝ) / (K : ℝ)
  let c₁ := (epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * tau / 4
  let c₂ := (K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ))
  let fY := fun i => powB i * (y i : ℝ)
  let fU := fun i => powB i * (size i : ℝ)
  let fut := fun i => ∑ j ∈ L with i < j, (size j : ℝ)
  have hB : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  have hB0 := zero_lt_one.trans hB
  have hβ : 0 ≤ β := div_nonneg (sub_pos.mpr hB).le hB0.le
  have hτ : 0 ≤ τ := by dsimp [τ]; norm_num [boost, K, kappa, nu]
  have hγ : 0 ≤ (gamma : ℝ) := by exact_mod_cast gamma_pos.le
  have h₁ : 0 ≤ c₁ := by dsimp [c₁]; norm_num [epsilon, alpha, cub, mu, rho, kappa, u, d, K, nu, boost, tau, t]
  have h₂ : 0 ≤ c₂ := by dsimp [c₂]; norm_num [K, kappa, nu, rho, boost, tau, t]
  have h₀ : 0 ≤ (a0 : ℝ) := by norm_num [a0, d]
  have hp (i : ℤ) : 0 ≤ powB i := (zpow_pos hB0 i).le
  have hgeom (S : Finset ℤ) (hSL : S ⊆ L) : β * ∑ i ∈ S, powB i ≤ m := by
    by_cases hL : L.Nonempty
    · let l := L.max' hL
      have hs := (sum_zpow_lt_upper (B : ℝ) hB S (l + 1)
        (fun i hi => Int.lt_add_one_iff.mpr (le_max' L i (hSL hi)))).le
      rw [zpow_add_one₀ hB0.ne'] at hs
      calc
        _ ≤ β * ((B : ℝ) ^ l * B / (B - 1)) := mul_le_mul_of_nonneg_left hs hβ
        _ = (B : ℝ) ^ l := by dsimp [β]; field_simp [hB0.ne', (sub_pos.mpr hB).ne']
        _ ≤ m := hmax l (max'_mem L hL)
    · have hs : S = ∅ := eq_empty_of_forall_notMem (fun i hi => hL ⟨i, hSL hi⟩)
      simpa [hs] using hm
  have hU : (∑ i ∈ A, fU i) ≤ ∑ i ∈ L, fU i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hp i) (Nat.cast_nonneg _))
  have hY : (∑ i ∈ L, fY i) = (∑ i ∈ A, fY i) + ∑ i ∈ C, fY i :=
    (sum_filter_add_sum_filter_not L (fun i => kappa ≤ size i) fY).symm
  have hC : β * (∑ i ∈ C, fY i) ≤ (kappa : ℝ) * m := by
    have hlocal : (∑ i ∈ C, fY i) ≤ (kappa : ℝ) * ∑ i ∈ C, powB i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hmem := mem_filter.mp hi
      have hi' : (y i : ℝ) ≤ (kappa : ℝ) := by exact_mod_cast (hy i hmem.1).trans (by omega : size i ≤ kappa)
      rw [mul_comm (kappa : ℝ)]
      exact mul_le_mul_of_nonneg_left hi' (hp i)
    calc
      _ ≤ β * ((kappa : ℝ) * ∑ i ∈ C, powB i) := mul_le_mul_of_nonneg_left hlocal hβ
      _ = (kappa : ℝ) * (β * ∑ i ∈ C, powB i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom C (filter_subset _ _)) (Nat.cast_nonneg _)
  have hF : (∑ i ∈ A, powB i * fut i) ≤ (∑ i ∈ L, fU i) / ((B : ℝ) - 1) :=
    higher_weight_cost (B : ℝ) hB L A (fun i => (size i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have hA := hgeom A (filter_subset _ _)
  have hR : (∑ i ∈ A, τ * (powB i * ((gamma : ℝ) * y i - c₁ * size i - c₂ * fut i - a0))) ≤
      ∑ i ∈ A, powB i * rank i := by
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h27 i hi) (hp i)
  have hsum : (∑ i ∈ A, τ * (powB i * ((gamma : ℝ) * y i - c₁ * size i - c₂ * fut i - a0))) =
      τ * ((gamma : ℝ) * (∑ i ∈ A, fY i) - c₁ * (∑ i ∈ A, fU i) -
        c₂ * (∑ i ∈ A, powB i * fut i) - (a0 : ℝ) * ∑ i ∈ A, powB i) := by
    calc
      _ = ∑ i ∈ A, τ * ((gamma : ℝ) * fY i - c₁ * fU i - c₂ * (powB i * fut i) - (a0 : ℝ) * powB i) := by
        apply sum_congr rfl
        intro i hi
        dsimp only [fY, fU]
        ring
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [hsum] at hR
  have hloss : (loss B : ℝ) = c₁ + c₂ / ((B : ℝ) - 1) := by simp [loss, c₁, c₂]
  change τ * (β * ((gamma : ℝ) * (∑ i ∈ L, fY i) - (loss B : ℝ) * (∑ i ∈ L, fU i)) -
    ((gamma : ℝ) * kappa + a0) * m) ≤ β * ∑ i ∈ A, powB i * rank i
  rw [hloss, hY]
  have hS := mul_le_mul_of_nonneg_left hR hβ
  have hY' := mul_le_mul_of_nonneg_left hC hγ
  have hU' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU h₁) hβ
  have hF' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF h₂) hβ
  have hA' := mul_le_mul_of_nonneg_left hA h₀
  have hcombine := add_le_add (add_le_add hY' hU') (add_le_add hF' hA')
  have hcombine' := mul_le_mul_of_nonneg_left hcombine hτ
  simp only [div_eq_mul_inv] at hcombine' ⊢
  linear_combination hS + hcombine'

end TightCorner


