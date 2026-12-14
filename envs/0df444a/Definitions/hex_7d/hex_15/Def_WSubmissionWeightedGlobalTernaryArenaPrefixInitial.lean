-- Prove2me | Definitions.hex_7d.hex_15.Def_WSubmissionWeightedGlobalTernaryArenaPrefixInitial
-- name    : WSubmissionWeightedGlobalTernaryArenaPrefixInitial
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:19:54.156048+00:00
-- url     : https://prove2.me/theorems/7d15cd88-8c6e-5f24-ad97-793ea91608d1
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrefixInitial
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_a9.hex_99.Def_WSubmissionWeightedGlobalTernaryArenaPrefixPotential
import Definitions.hex_8f.hex_ad.Def_WSubmissionThreeSumTernaryPairedInitialBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixInitial
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverLocal
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaPrefixGroups WeightedGlobalArenaPrefixPairs WeightedGlobalArenaPrefixPotential
open TernaryPairedPotential TernaryPairedContraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F Λ : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input) (L R : ℕ→Fin Λ→ℤ)
    (row : ℕ→(Fin Λ→ZMod p)→ₗ[ZMod p] ZMod p) (root : ℕ→ℕ→ZMod p)
    (Q : WeightedGlobalGoodOutputCatalog.Output m)

theorem initial_index_card (K : ℕ) :
    Fintype.card ((M maps τ cap I L R row root).Index 0 K)≤I.requesterCount*(I.nB*I.nC)^K := by
  let M := M maps τ cap I L R row root
  have hG : Fintype.card (M.Group 0)≤I.requesterCount := by
    have hh := Fintype.card_le_of_injective (fun g : M.Group 0 => g.val.1) (by
      intro g h he
      apply Subtype.ext
      exact Prod.ext he (funext (fun i => Fin.elim0 i)))
    simpa using hh
  have hP (g : M.Group 0) : Fintype.card (M.Pair g)≤I.nB*I.nC := by
    have hh := Fintype.card_le_of_injective (fun x : M.Pair g => x.val.1) (by
      intro x y he
      apply Subtype.ext
      exact Prod.ext he (funext (fun i => Fin.elim0 i)))
    simpa using hh
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _g : M.Group 0, (I.nB*I.nC)^K := by
      apply sum_le_sum
      intro g hg
      simpa using Nat.pow_le_pow_left (hP g) K
    _ = Fintype.card (M.Group 0)*(I.nB*I.nC)^K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hG

theorem initial_bound (K b : ℕ) (hL : ∀ i j, (L i j).natAbs≤b) (hR : ∀ i j, (R i j).natAbs≤b) :
    value maps τ cap I L R row root Q 0 K≤
      I.requesterCount*(I.nB*I.nC)^K*Λ^(K+K)*((K+K).factorial*b^(K+K))^2 := by
  rw [value_eq_model]
  have hm (x : (M maps τ cap I L R row root).Index 0 K) :
      minorWeight ((M maps τ cap I L R row root).matrix x)≤Λ^(K+K)*((K+K).factorial*b^(K+K))^2 := by
    apply minorWeight_le _ b
    intro i j
    unfold WeightedGlobalNativePrefixLineage.Model.matrix
    cases finSumFinEquiv.symm i with
    | inl k => exact hL _ _
    | inr k => exact hR _ _
  unfold potential
  calc
    _ ≤ ∑ _x : (M maps τ cap I L R row root).Index 0 K, Λ^(K+K)*((K+K).factorial*b^(K+K))^2 :=
      sum_le_sum (fun x hx => hm x)
    _ = Fintype.card ((M maps τ cap I L R row root).Index 0 K)*
        (Λ^(K+K)*((K+K).factorial*b^(K+K))^2) := by simp
    _ ≤ (I.requesterCount*(I.nB*I.nC)^K)*(Λ^(K+K)*((K+K).factorial*b^(K+K))^2) :=
      Nat.mul_le_mul_right _ (initial_index_card maps τ cap I L R row root K)
    _ = _ := by ring

theorem actual_initializer_bound (K b n : ℕ)
    (hL : ∀ i j, (L i j).natAbs≤b) (hR : ∀ i j, (R i j).natAbs≤b)
    (hB : I.nB≤n) (hC : I.nC≤n) :
    value maps τ cap I L R row root Q 0 K≤
      I.requesterCount*n^(2*K)*Λ^(2*K)*((2*K).factorial*b^(2*K))^2 := by
  have hh := initial_bound maps τ cap I L R row root Q K b hL hR
  have hc : (I.nB*I.nC)^K≤n^(2*K) := by
    calc
      _ ≤ (n*n)^K := Nat.pow_le_pow_left (Nat.mul_le_mul hB hC) K
      _ = _ := by rw [←pow_two,←pow_mul]
  have he : K+K=2*K := by omega
  rw [he] at hh
  exact hh.trans (by gcongr)

end ThreeSum.WeightedGlobalArenaPrefixInitial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


