-- Prove2me | Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
-- name    : GroundTheory_PAdicHodge_RobbaBounded
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:37:16.159187+00:00
-- url     : https://prove2.me/theorems/8ebbd659-08a9-49c5-8c27-396490199a22
-- title:
--   Robba Bounded
-- statement:
--   Definitions and structural lemmas for Robba Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Theorems.hex_c9.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_finite_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_58.hex_14.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_single_zero_one
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a b u : ℤ → K} {ρ : ℝ}
theorem gaussNorm_cmul_le (hρ : 0 < ρ) (ha : ConvergesAt a ρ) (hb : ConvergesAt b ρ) :
    gaussNorm (cmul a b) ρ ≤ gaussNorm a ρ * gaussNorm b ρ :=
  gaussNorm_le fun n => norm_cmul_mul_zpow_le hρ
    (mul_nonneg (gaussNorm_nonneg hρ) (gaussNorm_nonneg hρ)) fun i =>
      mul_le_mul (ha.le_gaussNorm i) (hb.le_gaussNorm _) (by positivity) (gaussNorm_nonneg hρ)
def cpow (u : ℤ → K) : ℕ → ℤ → K
  | 0 => Pi.single 0 1
  | k + 1 => cmul u (cpow u k)
theorem ConvergesAt.cpow (hρ : 0 < ρ) (hu : ConvergesAt u ρ) : ∀ k, ConvergesAt (cpow u k) ρ
  | 0 => convergesAt_single 0 1 ρ
  | k + 1 => hu.cmul hρ (hu.cpow hρ k)
theorem gaussNorm_cpow_le (hρ : 0 < ρ) (hu : ConvergesAt u ρ) :
    ∀ k, gaussNorm (cpow u k) ρ ≤ gaussNorm u ρ ^ k
  | 0 => by simp [cpow, gaussNorm_single_zero_one hρ]
  | k + 1 => by
    rw [pow_succ']
    exact (gaussNorm_cmul_le hρ hu (hu.cpow hρ k)).trans
      (mul_le_mul_of_nonneg_left (gaussNorm_cpow_le hρ hu k) (gaussNorm_nonneg hρ))
theorem weight_cpow_le (hρ : 0 < ρ) (hu : ConvergesAt u ρ) (k : ℕ) (n : ℤ) :
    ‖cpow u k n‖ * ρ ^ n ≤ gaussNorm u ρ ^ k :=
  ((hu.cpow hρ k).le_gaussNorm n).trans (gaussNorm_cpow_le hρ hu k)
def geomInv (u : ℤ → K) : ℤ → K := fun n => ∑' k : ℕ, (-1) ^ k * cpow u k n
theorem ConvergesAt.geomInv (hρ : 0 < ρ) (hu : ConvergesAt u ρ) (hq : gaussNorm u ρ < 1) :
    ConvergesAt (geomInv u) ρ := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun n =>
    lt_of_lt_of_le hx (by positivity), fun ε hε => ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) hq
  have hS : (⋃ k ∈ Finset.range k₀, {n : ℤ | ε / 2 ≤ ‖Laurent.cpow u k n‖ * ρ ^ n}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => (hu.cpow hρ k).finite_le (half_pos hε)
  refine Filter.eventually_cofinite.2 (hS.subset fun n hn => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hn
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, not_exists, not_and, not_le]
    at hcon
  have hρn : 0 < ρ ^ n := zpow_pos hρ n
  have : ‖Laurent.geomInv u n‖ * ρ ^ n ≤ ε / 2 := by
    rw [← le_div_iff₀ hρn]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, le_div_iff₀ hρn]
    rcases lt_or_ge k k₀ with hk | hk
    · exact (hcon k hk).le
    · exact (weight_cpow_le hρ hu k n).trans ((pow_le_pow_of_le_one (gaussNorm_nonneg hρ)
        hq.le hk).trans hk₀.le)
  linarith
end Laurent
namespace Robba
instance : Nontrivial (Robba K) :=
  ⟨⟨0, 1, fun h => by simpa using congrFun (congrArg Robba.coeff h) 0⟩⟩
end Robba
namespace Robba
variable [IsDiscreteValuationRing (normInteger K)]
end Robba
end GroundTheory.PAdicHodge


