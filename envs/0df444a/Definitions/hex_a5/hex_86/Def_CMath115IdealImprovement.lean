-- Prove2me | Definitions.hex_a5.hex_86.Def_CMath115IdealImprovement
-- name    : CMath115IdealImprovement
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T06:03:43.280861+00:00
-- url     : https://prove2.me/theorems/a5867558-d77f-5329-875e-2a3803021610
-- title:
--   Contingency CMath115IdealImprovement
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_f9.hex_d5.Def_CMath115IdealRepairRefinement
/-
SPDX-License-Identifier: Apache-2.0
BigoSpeedrun improvement of EcoDataLab/contingency-tables (Apache-2.0):
sharper envelope for the *same* ideal auxiliary chain, obtaining
20400*d^17 in place of 80000*d^17 (p=17, A=20400); improves the previous 30000.

Upstream (Math115.PhysicalRepairRefinement) bounds
  refinedConstant p U ≤ d^3 * U^4   (p ≤ d, U ≥ 2, d ≥ 11)
using (U+1) ≤ 3/2 U and Young parameter t = d.
At the ideal scales U = 5*d^3 the (U+1)^4/U^4 factor is ≈ 1 and the
optimal Young parameter t = d^2 makes (1+1/t)p^2 ≈ d^2, so the true
same bound is refinedConstant ≤ (51/200) * d^3 * U^4 uniformly (exact ratio
tends to 1/4; (51/200) is what the Young t=d^2 route gives with the sharp
(123/121) factor from d^2 ≥ 121).  Hence chain_poincare ≤ 128 * (51/200) * d^5 U^4
= (816/25) * d^5 U^4, and with U = 5d^3, ≤ (816/25)*5^4 d^17 = 20400 d^17.
No chain, state space, or hypothesis is changed.
-/

namespace Math115.IdealImprovement

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open CompletionCounts SmallGraphProfiles Math115.IdealOracleScales
open Math115.PhysicalFullVariance Math115.PhysicalRepairRefinement
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open FirstPaperPhysicalMarginal PaddedCompletions
open SmallContextEnumeration RowMajorEnumeration FiniteExposureVariance IntegerWeightedTransport
open SmallGraphProfiles Math115.ReducedSmallChain Math115.ReducedAllSmallChain
open OAI.ContingencyTables.CompletionTranslation
open scoped BigOperators Classical

/-- Sharper transversal envelope at large U. -/
theorem transversal_le_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    transversalConstant p U ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ) ^ 4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ^ 3 ≤ U := by exact_mod_cast hU
  have h1331 : (1331 : ℝ) ≤ U := by
    have h1 : (11 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by gcongr
    nlinarith only [h1, hUR]
  have hUpos : (0 : ℝ) < U := by linarith
  have hpR : (p : ℝ) ≤ d := by exact_mod_cast hp
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  have hU1 : (U : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * U := by linarith
  have hT : (U : ℝ) * ((U : ℝ) + 1) / 2 ≤ (1001 / 2000 : ℝ) * (U : ℝ)^2 := by
    nlinarith only [hU1, hUpos, mul_le_mul_of_nonneg_left hU1 hUpos.le]
  have hq : ((U : ℝ) + 1) ^ 2 ≤ (1002001 / 1000000 : ℝ) * (U : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (U : ℝ) + 1 := by linarith
    have h1 := mul_le_mul hU1 hU1 hnonneg (by positivity : (0:ℝ) ≤ (1001/1000) * (U:ℝ))
    nlinarith only [h1, sq_nonneg (U : ℝ)]
  have hU2 : (1 : ℝ) ≤ (U : ℝ)^2 := by nlinarith only [h1331]
  have hdU2 : (11 : ℝ) * (U : ℝ)^2 ≤ (d : ℝ) * (U : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hdR (sq_nonneg _)
  have hinner : 2 + ((p - 1 : ℕ) : ℝ) * ((U : ℝ) + 1) ^ 2 / 2 ≤
      (5011 / 10000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
    have hpc := mul_le_mul_of_nonneg_right hpminus (sq_nonneg ((U : ℝ) + 1))
    have hdq := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)
    have hU2ge : (1331 : ℝ)^2 ≤ (U : ℝ)^2 := by gcongr
    have hterm : (2 : ℝ) ≤ (1 / 100000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
      nlinarith only [hU2ge, hdR]
    nlinarith only [hpc, hdq, hterm, hdU2, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
  unfold transversalConstant
  calc
    _ ≤ ((1001 / 2000 : ℝ) * (U : ℝ)^2) * ((5011 / 10000 : ℝ) * (d : ℝ) * (U : ℝ)^2) :=
      mul_le_mul hT hinner (by positivity) (by positivity)
    _ = (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by ring
    _ ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by
      have hnn : (0 : ℝ) ≤ (d : ℝ) * (U : ℝ)^4 := by positivity
      nlinarith only [hnn]

theorem refinedConstant_le_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    refinedConstant p U ≤ (51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ^ 3 ≤ U := by exact_mod_cast hU
  have hp2 : (p : ℝ)^2 ≤ (d : ℝ)^2 := by
    have := mul_le_mul (show (p:ℝ) ≤ d by exact_mod_cast hp) (show (p:ℝ) ≤ d by exact_mod_cast hp)
      (Nat.cast_nonneg p) hd0.le
    nlinarith only [this]
  have h121 : (121 : ℝ) ≤ (d : ℝ)^2 := by
    have h1 : (11 : ℝ)^2 ≤ (d : ℝ)^2 := by gcongr
    nlinarith only [h1]
  have hm : 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 ≤ (123 / 121 : ℝ) * (d : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show (0 : ℝ) ≤ 1 + 1 / (d : ℝ)^2 by positivity)
    have he : (1 + 1 / (d : ℝ)^2) * (d : ℝ)^2 = (d : ℝ)^2 + 1 := by
      field_simp [ne_of_gt (pow_pos hd0 2)]
    rw [he] at hmul
    nlinarith only [hmul, h121]
  have htrans : transversalConstant p U ≤ (5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4 :=
    transversal_le_ideal p d U hd hU hp
  have hrest : 1 + (d : ℝ)^2 ≤ (d : ℝ)^3 * (U : ℝ)^4 / 100000 := by
    have hU4 : (1331 : ℝ)^4 ≤ (U : ℝ)^4 := by
      have h1331 : (1331 : ℝ) ≤ U := by
        have h1 : (11 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by gcongr
        nlinarith only [h1, hUR]
      gcongr
    have hd3ge : (11 : ℝ) * (d : ℝ)^2 ≤ (d : ℝ)^3 := by
      have h := mul_le_mul_of_nonneg_right hdR (sq_nonneg (d : ℝ))
      nlinarith only [h]
    have hprod : (d : ℝ)^3 * (1331 : ℝ)^4 ≤ (d : ℝ)^3 * (U : ℝ)^4 :=
      mul_le_mul_of_nonneg_left hU4 (by positivity)
    nlinarith only [hprod, hd3ge, h121]
  calc
    refinedConstant p U ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p U + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p U)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((5016011 / 20000000 : ℝ) * (d : ℝ) * (U : ℝ)^4) + (d : ℝ)^3 * (U : ℝ)^4 / 100000 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p U) (by positivity)
      linarith only [h, hrest]
    _ ≤ (51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (U : ℝ)^4 := by positivity
      nlinarith only [hpos]

/-- Improved reference-chain budget: (816/25)*d^5*U^4 (upstream: 128*d^5*U^4). -/
theorem referenceProposal_budget_ideal (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ^ 3 ≤ U) (hp : p ≤ d) :
    2 * refinedConstant p U / smallProposal d ≤ (816 / 25 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p U) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p U) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p U))
    _ ≤ (2 * ((51 / 200 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_ideal p d U hd hU hp) (by norm_num)
    _ = (816 / 25 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by ring

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem selectedChain_poincare_exact_ideal (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (ReducedSmallChain.States r c U L)] (hU : 2 ≤ U)
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (hUbig : (dimensionAllowance (I := I) (J := J)) ^ 3 ≤ U) (H : ReducedSmallChain.States r c U L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      ((816 / 25 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 * (U : ℝ)^4) *
        (ReducedAllSmallChain.selectedChain r c U L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c U)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c U L hU hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_ideal _ _ U hd11 hUbig hp)
      ((ReducedAllSmallChain.selectedChain r c U L).energy_nonneg H))

/-- **Improved headline**: inverse gap of the ideal auxiliary (feasible)
chain ≤ 20400 * d^17, d = 10+(m+1)(n+1). Upstream: 80000*d^17. -/
theorem feasibleChain_poincare_d17_improved (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ) :
    (Math115.IdealOracleScales.feasibleChain r c htotal).variance H ≤
      ((20400 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (Math115.IdealOracleScales.feasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 1 ≤ d := by dsimp [d, dimensionAllowance]; omega
  letI := PhysicalStateNonempty.states_nonempty r c (cutoff (I := I) (J := J))
    (padding (I := I) (J := J)) htotal
  have hUbig : d ^ 3 ≤ idealU d := by unfold idealU; omega
  have hU2 : 2 ≤ idealU d := threshold_at_least_two d hd
  have hL : 3 * d ≤ idealL d := padding_at_least_three_dimension d
  have h := selectedChain_poincare_exact_ideal r c (idealU d) (idealL d) hU2 hL hUbig H
  change (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).variance H ≤
    ((816 / 25 : ℝ) * (d : ℝ)^5 * ((idealU d : ℕ) : ℝ)^4) *
      (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).energy H at h
  have henergy : (0 : ℝ) ≤ (Math115.IdealOracleScales.selectedChain r c).energy H :=
    (Math115.IdealOracleScales.selectedChain r c).energy_nonneg H
  have hcoef : (816 / 25 : ℝ) * (d : ℝ)^5 * ((idealU d : ℕ) : ℝ)^4 ≤ 20400 * (d : ℝ)^17 := by
    have hdR : (0 : ℝ) ≤ d := by positivity
    have hUeq : ((idealU d : ℕ) : ℝ) = 5 * (d : ℝ)^3 := by unfold idealU; push_cast; ring
    rw [hUeq]
    have hnn : (0 : ℝ) ≤ (d : ℝ)^5 * ((5 * (d : ℝ)^3)^4) := by positivity
    nlinarith only [hnn]
  exact h.trans (mul_le_mul_of_nonneg_right hcoef henergy)

/-! ## Exponent reduction: linear cutoff `U = d`, padding `L = 3d`

The upstream exact refined theorem (`selectedChain_poincare_exact_refined`)
needs only `2 ≤ U` and `3d ≤ L`; state-nonemptiness and the capacity
hypotheses hold for every `U, L`.  Hence the ideal scales `U = 5d^3` are
not forced: with `U = d` we get `(U+1) ≤ (12/11)U` and the same argument
gives `refinedConstant ≤ (1/3) d^3 U^4`, i.e. chain `≤ (128/3) d^5 U^4`,
hence at `U=d`: **`43 * d^9`** (exact worst ratio is only 0.2986). -/

theorem transversal_le_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    transversalConstant p U ≤ (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ) ^ 4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ≤ U := by exact_mod_cast hU
  have hU11 : (11 : ℝ) ≤ U := le_trans hdR hUR
  have hUpos : (0 : ℝ) < U := by linarith
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  have hU1 : (U : ℝ) + 1 ≤ (12 / 11 : ℝ) * U := by
    have h1U : (1 : ℝ) ≤ (1 / 11) * (U : ℝ) := by linarith
    linarith
  have hT : (U : ℝ) * ((U : ℝ) + 1) / 2 ≤ (6 / 11 : ℝ) * (U : ℝ)^2 := by
    nlinarith only [hU1, hUpos, mul_le_mul_of_nonneg_left hU1 hUpos.le]
  have hq : ((U : ℝ) + 1) ^ 2 ≤ (144 / 121 : ℝ) * (U : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (U : ℝ) + 1 := by linarith
    have h1 := mul_le_mul hU1 hU1 hnonneg (by positivity : (0:ℝ) ≤ (12/11) * (U:ℝ))
    nlinarith only [h1, sq_nonneg (U : ℝ)]
  have hinner : 2 + ((p - 1 : ℕ) : ℝ) * ((U : ℝ) + 1) ^ 2 / 2 ≤
      (597 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
    have hpc := mul_le_mul_of_nonneg_right hpminus (sq_nonneg ((U : ℝ) + 1))
    have hdq := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)
    have hU2ge : (121 : ℝ) ≤ (U : ℝ)^2 := by nlinarith only [hU11]
    have hterm : (2 : ℝ) ≤ (3 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2 := by
      nlinarith only [hU2ge, hdR, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
    nlinarith only [hpc, hdq, hterm, hdR, hU2ge, mul_nonneg hd0.le (sq_nonneg (U : ℝ))]
  unfold transversalConstant
  calc
    _ ≤ ((6 / 11 : ℝ) * (U : ℝ)^2) * ((597 / 1000 : ℝ) * (d : ℝ) * (U : ℝ)^2) :=
      mul_le_mul hT hinner (by positivity) (by positivity)
    _ = (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4 := by ring

theorem refinedConstant_le_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    refinedConstant p U ≤ (1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hUR : (d : ℝ) ≤ U := by exact_mod_cast hU
  have hp2 : (p : ℝ)^2 ≤ (d : ℝ)^2 := by
    have := mul_le_mul (show (p:ℝ) ≤ d by exact_mod_cast hp) (show (p:ℝ) ≤ d by exact_mod_cast hp)
      (Nat.cast_nonneg p) hd0.le
    nlinarith only [this]
  have h121 : (121 : ℝ) ≤ (d : ℝ)^2 := by
    have h1 : (11 : ℝ)^2 ≤ (d : ℝ)^2 := by gcongr
    nlinarith only [h1]
  have hm : 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 ≤ (123 / 121 : ℝ) * (d : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show (0 : ℝ) ≤ 1 + 1 / (d : ℝ)^2 by positivity)
    have he : (1 + 1 / (d : ℝ)^2) * (d : ℝ)^2 = (d : ℝ)^2 + 1 := by
      field_simp [ne_of_gt (pow_pos hd0 2)]
    rw [he] at hmul
    nlinarith only [hmul, h121]
  have htrans : transversalConstant p U ≤ (3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4 :=
    transversal_le_linear p d U hd hU hp
  have hrest : 1 + (d : ℝ)^2 ≤ (d : ℝ)^3 * (U : ℝ)^4 / 1000 := by
    have hU4 : (d : ℝ)^4 ≤ (U : ℝ)^4 := by gcongr
    have hd7 : (d : ℝ)^7 ≤ (d : ℝ)^3 * (U : ℝ)^4 := by
      have h := mul_le_mul_of_nonneg_left hU4 (by positivity : (0:ℝ) ≤ (d:ℝ)^3)
      nlinarith only [h]
    have hd5 : (161051 : ℝ) ≤ (d : ℝ)^5 := by
      have h11 : (11 : ℝ)^5 ≤ (d : ℝ)^5 := by gcongr
      nlinarith only [h11]
    have hd2nn : (0 : ℝ) ≤ (d : ℝ)^2 := sq_nonneg _
    nlinarith only [hd7, hd5, hdR, h121, hd2nn, mul_le_mul_of_nonneg_right hd5 hd2nn, sq_nonneg ((d : ℝ) - 11)]
  calc
    refinedConstant p U ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p U + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p U)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((3582 / 11000 : ℝ) * (d : ℝ) * (U : ℝ)^4) + (d : ℝ)^3 * (U : ℝ)^4 / 1000 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p U) (by positivity)
      linarith only [h, hrest]
    _ ≤ (1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (U : ℝ)^4 := by positivity
      nlinarith only [hpos]

theorem referenceProposal_budget_linear (p d U : ℕ)
    (hd : 11 ≤ d) (hU : d ≤ U) (hp : p ≤ d) :
    2 * refinedConstant p U / smallProposal d ≤ (128 / 3 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p U) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p U) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p U))
    _ ≤ (2 * ((1 / 3 : ℝ) * (d : ℝ)^3 * (U : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_linear p d U hd hU hp) (by norm_num)
    _ = (128 / 3 : ℝ) * (d : ℝ)^5 * (U : ℝ)^4 := by ring

theorem selectedChain_poincare_exact_linear (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (ReducedSmallChain.States r c U L)] (hU : 2 ≤ U)
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (hUbig : dimensionAllowance (I := I) (J := J) ≤ U) (H : ReducedSmallChain.States r c U L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      ((128 / 3 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5 * (U : ℝ)^4) *
        (ReducedAllSmallChain.selectedChain r c U L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c U)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c U L hU hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_linear _ _ U hd11 hUbig hp)
      ((ReducedAllSmallChain.selectedChain r c U L).energy_nonneg H))

/-- The linear-cutoff ideal states at `U = d`, `L = 3d`. -/
abbrev LinearStates (r : I → ℕ) (c : J → ℕ) :=
  ReducedSmallChain.States r c (dimensionAllowance (I := I) (J := J))
    (3 * dimensionAllowance (I := I) (J := J))

noncomputable def linearFeasibleChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (LinearStates r c) := by
  letI := PhysicalStateNonempty.states_nonempty r c
    (dimensionAllowance (I := I) (J := J)) (3 * dimensionAllowance (I := I) (J := J)) htotal
  exact ReducedAllSmallChain.selectedChain r c _ _

/-- **Big improvement**: inverse gap of the ideal auxiliary chain at linear
cutoff `U = d`, padding `L = 3d`, is `≤ 43 * d^9` (upstream: `80000 * d^17`
at `U = 5d^3`; previous improvement `20400 * d^17`). -/
theorem linearFeasibleChain_poincare_d9 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : LinearStates r c → ℝ) :
    (linearFeasibleChain r c htotal).variance H ≤
      ((43 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^9) *
        (linearFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  letI := PhysicalStateNonempty.states_nonempty r c d (3 * d) htotal
  have h := selectedChain_poincare_exact_linear r c d (3 * d) (by omega) le_rfl le_rfl H
  have henergy : (0 : ℝ) ≤ (linearFeasibleChain r c htotal).energy H :=
    (linearFeasibleChain r c htotal).energy_nonneg H
  have hcoef : (128 / 3 : ℝ) * (d : ℝ)^5 * (d : ℝ)^4 ≤ 43 * (d : ℝ)^9 := by
    have hnn : (0 : ℝ) ≤ (d : ℝ)^9 := by positivity
    nlinarith only [hnn]
  exact h.trans (mul_le_mul_of_nonneg_right hcoef henergy)

/-! ## Constant cutoff `U = 2`: the exponent drops to `d^5`

Nothing in the upstream hypotheses forces `U` to grow with `d`
(`2 ≤ U`, `3d ≤ L` only).  At the constant cutoff `U = 2` the exact
`refinedConstant` ratio `/(d^3 * 2^4)` tends to `(3/2)^3/4 = 27/32 < 7/8`,
so the chain bound is `128 * (7/8) * 2^4 * d^5 = 1792 * d^5`.  For every
`d ≥ 11` this dominates both `43 * d^9` (ratio `1792/43 ≤ d^4`) and
`20400 * d^17`. -/

theorem transversal_le_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    transversalConstant p 2 ≤ (27 / 2 : ℝ) * (d : ℝ) := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hpminus : ((p - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have h : ((p - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hp 1
    simpa only [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] using h
  unfold transversalConstant
  push_cast
  nlinarith only [hpminus, hdR]

theorem refinedConstant_le_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    refinedConstant p 2 ≤ (7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp2 : (p : ℝ)^2 ≤ (d : ℝ)^2 := by
    have := mul_le_mul (show (p:ℝ) ≤ d by exact_mod_cast hp) (show (p:ℝ) ≤ d by exact_mod_cast hp)
      (Nat.cast_nonneg p) hd0.le
    nlinarith only [this]
  have h121 : (121 : ℝ) ≤ (d : ℝ)^2 := by
    have h1 : (11 : ℝ)^2 ≤ (d : ℝ)^2 := by gcongr
    nlinarith only [h1]
  have hm : 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 ≤ (123 / 121 : ℝ) * (d : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show (0 : ℝ) ≤ 1 + 1 / (d : ℝ)^2 by positivity)
    have he : (1 + 1 / (d : ℝ)^2) * (d : ℝ)^2 = (d : ℝ)^2 + 1 := by
      field_simp [ne_of_gt (pow_pos hd0 2)]
    rw [he] at hmul
    nlinarith only [hmul, h121]
  have htrans : transversalConstant p 2 ≤ (27 / 2 : ℝ) * (d : ℝ) :=
    transversal_le_const2 p d hd hp
  have hrest : 1 + (d : ℝ)^2 ≤ (1 / 100 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
    nlinarith only [hdR, h121, sq_nonneg ((d : ℝ) - 11), sq_nonneg (d : ℝ)]
  calc
    refinedConstant p 2 ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
        transversalConstant p 2 + 1 + (d : ℝ)^2 :=
      sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p 2)
        (pow_pos hd0 2)
    _ ≤ (123 / 121 : ℝ) * (d : ℝ)^2 * ((27 / 2 : ℝ) * (d : ℝ)) + (1 / 100 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
      have h := mul_le_mul hm htrans (transversalConstant_nonnegative p 2) (by positivity)
      linarith only [h, hrest]
    _ ≤ (7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
      have hpos : (0 : ℝ) ≤ (d : ℝ)^3 * (2 : ℝ)^4 := by positivity
      nlinarith only [hpos]

theorem referenceProposal_budget_const2 (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    2 * refinedConstant p 2 / smallProposal d ≤ 1792 * (d : ℝ)^5 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p 2) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p 2) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p 2))
    _ ≤ (2 * ((7 / 8 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_const2 p d hd hp) (by norm_num)
    _ = 1792 * (d : ℝ)^5 := by ring

theorem selectedChain_poincare_exact_const2 (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 L)]
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : ReducedSmallChain.States r c 2 L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c 2 L).variance H ≤
      (1792 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (ReducedAllSmallChain.selectedChain r c 2 L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c 2)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c 2)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c 2 L (by norm_num) hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_const2 _ _ hd11 hp)
      ((ReducedAllSmallChain.selectedChain r c 2 L).energy_nonneg H))

/-- The constant-cutoff ideal states at `U = 2`, `L = 3d`. -/
abbrev ConstStates (r : I → ℕ) (c : J → ℕ) :=
  ReducedSmallChain.States r c 2 (3 * dimensionAllowance (I := I) (J := J))

noncomputable def constFeasibleChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (ConstStates r c) := by
  letI := PhysicalStateNonempty.states_nonempty r c 2
    (3 * dimensionAllowance (I := I) (J := J)) htotal
  exact ReducedAllSmallChain.selectedChain r c _ _

/-- **Best bound**: inverse gap of the ideal auxiliary chain at constant
cutoff `U = 2`, padding `L = 3d`, is `≤ 1792 * d^5`, `d = 10+(m+1)(n+1) ≥ 11`.
(Upstream `80000 * d^17` at `U = 5d^3`; intermediate `20400 * d^17`,
`43 * d^9` at `U = d`.)  Nothing in the proved ideal-chain hypotheses
forces `U` to grow with `d`. -/
theorem constFeasibleChain_poincare_d5 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : ConstStates r c → ℝ) :
    (constFeasibleChain r c htotal).variance H ≤
      ((1792 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (constFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  letI := PhysicalStateNonempty.states_nonempty r c 2 (3 * d) htotal
  have h := selectedChain_poincare_exact_const2 r c (3 * d) le_rfl H
  have henergy : (0 : ℝ) ≤ (constFeasibleChain r c htotal).energy H :=
    (constFeasibleChain r c htotal).energy_nonneg H
  exact h.trans (mul_le_mul_of_nonneg_right le_rfl henergy)

/-! ## Optimal constant at `U = 2`: `1728 * d^5`

With the exact `transversalConstant p 2 = 27p/2 - 15/2` (`p ≥ 1`), the
Young-`t=d^2` bound is `(d^2+2)(27d/2-15/2) + d^2 + 1`, whose ratio to
`16 d^3` is `27/32 - (13/32)/d + O(1/d^2) < 27/32` for all `d ≥ 11`
(the exact `refinedConstant` ratio also tends to `27/32` from below).
Hence `A = 128 * 16 * 27/32 = 1728`, optimal for this chain/proposal route. -/

theorem transversal_const2_exact (p : ℕ) (hp : 1 ≤ p) :
    transversalConstant p 2 = (27 / 2 : ℝ) * (p : ℝ) - 15 / 2 := by
  have hpm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  unfold transversalConstant
  rw [hpm]
  push_cast
  ring

theorem refinedConstant_le_const2_opt (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    refinedConstant p 2 ≤ (27 / 32 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp2 : (p : ℝ)^2 ≤ (d : ℝ)^2 := by
    have := mul_le_mul (show (p:ℝ) ≤ d by exact_mod_cast hp) (show (p:ℝ) ≤ d by exact_mod_cast hp)
      (Nat.cast_nonneg p) hd0.le
    nlinarith only [this]
  have hm : 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 ≤ (d : ℝ)^2 + 2 := by
    have hmul := mul_le_mul_of_nonneg_left hp2
      (show (0 : ℝ) ≤ 1 + 1 / (d : ℝ)^2 by positivity)
    have he : (1 + 1 / (d : ℝ)^2) * (d : ℝ)^2 = (d : ℝ)^2 + 1 := by
      field_simp [ne_of_gt (pow_pos hd0 2)]
    rw [he] at hmul
    linarith only [hmul]
  rcases Nat.eq_zero_or_pos p with hp0 | hppos
  · subst hp0
    have hT : transversalConstant 0 2 = 6 := by
      unfold transversalConstant
      norm_num
    unfold refinedConstant
    rw [hT]
    simp
    nlinarith only [hdR, sq_nonneg ((d : ℝ) - 11), mul_nonneg hd0.le (sq_nonneg (d : ℝ))]
  · have hTeq : transversalConstant p 2 = (27 / 2 : ℝ) * (p : ℝ) - 15 / 2 :=
      transversal_const2_exact p hppos
    have hTnn : (0 : ℝ) ≤ transversalConstant p 2 := transversalConstant_nonnegative p 2
    have hTle : transversalConstant p 2 ≤ (27 / 2 : ℝ) * (d : ℝ) - 15 / 2 := by
      rw [hTeq]
      have hpd : (p : ℝ) ≤ d := by exact_mod_cast hp
      linarith only [hpd]
    have hfactor : (0 : ℝ) ≤ 1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2 := by positivity
    calc
      refinedConstant p 2 ≤ (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) *
          transversalConstant p 2 + 1 + (d : ℝ)^2 :=
        sqrt_coefficient_le_young _ _ _ (sq_nonneg _) (transversalConstant_nonnegative p 2)
          (pow_pos hd0 2)
      _ ≤ ((d : ℝ)^2 + 2) * ((27 / 2 : ℝ) * (d : ℝ) - 15 / 2) + 1 + (d : ℝ)^2 := by
        have h2 : (1 + (1 + 1 / (d : ℝ)^2) * (p : ℝ)^2) * transversalConstant p 2 ≤
            ((d : ℝ)^2 + 2) * ((27 / 2 : ℝ) * (d : ℝ) - 15 / 2) :=
          mul_le_mul hm hTle hTnn (by positivity)
        linarith only [h2]
      _ ≤ (27 / 32 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4 := by
        nlinarith only [hdR, sq_nonneg ((d : ℝ) - 11), sq_nonneg (d : ℝ)]

theorem referenceProposal_budget_const2_opt (p d : ℕ) (hd : 11 ≤ d) (hp : p ≤ d) :
    2 * refinedConstant p 2 / smallProposal d ≤ 1728 * (d : ℝ)^5 := by
  have hproposal := smallProposal_bounds d (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrecip : 1 / smallProposal d ≤ 64 * (d : ℝ)^2 := by
    apply (div_le_iff₀ hproposal.1).mpr
    have h := (div_le_iff₀ (show (0 : ℝ) < 64 * (d : ℝ)^2 by positivity)).mp hproposal.2.1
    nlinarith only [h]
  calc
    _ = (2 * refinedConstant p 2) * (1 / smallProposal d) := by ring
    _ ≤ (2 * refinedConstant p 2) * (64 * (d : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hrecip (mul_nonneg (by norm_num) (refinedConstant_nonnegative p 2))
    _ ≤ (2 * ((27 / 32 : ℝ) * (d : ℝ)^3 * (2 : ℝ)^4)) * (64 * (d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (refinedConstant_le_const2_opt p d hd hp) (by norm_num)
    _ = 1728 * (d : ℝ)^5 := by ring

theorem selectedChain_poincare_exact_const2_opt (r : I → ℕ) (c : J → ℕ) (L : ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 L)]
    (hL : 3 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : ReducedSmallChain.States r c 2 L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c 2 L).variance H ≤
      (1728 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (ReducedAllSmallChain.selectedChain r c 2 L).energy H := by
  set d := dimensionAllowance (I := I) (J := J) with hd_def
  have hp : Fintype.card (Cells (firstPaperSmall r c 2)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c 2)).trans dimension_le_allowance
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  exact (selectedChain_poincare_exact_refined r c 2 L (by norm_num) hL H).trans
    (mul_le_mul_of_nonneg_right (referenceProposal_budget_const2_opt _ _ hd11 hp)
      ((ReducedAllSmallChain.selectedChain r c 2 L).energy_nonneg H))

/-- **Optimal constant on this route**: `≤ 1728 * d^5` at `U = 2`, `L = 3d`. -/
theorem constFeasibleChain_poincare_d5_opt (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : ConstStates r c → ℝ) :
    (constFeasibleChain r c htotal).variance H ≤
      ((1728 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (constFeasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  letI := PhysicalStateNonempty.states_nonempty r c 2 (3 * d) htotal
  have h := selectedChain_poincare_exact_const2_opt r c (3 * d) le_rfl H
  have henergy : (0 : ℝ) ≤ (constFeasibleChain r c htotal).energy H :=
    (constFeasibleChain r c htotal).energy_nonneg H
  exact h.trans (mul_le_mul_of_nonneg_right le_rfl henergy)

/-! ## Breakthrough: saturated proposal `β' = 1/(2D)` and near-unit acceptance

Two free parameters of `completionChain` are set wastefully upstream:
`β = smallProposal` (dyadic, `1/β ∈ [32d², 64d²]`) although the proposal
condition only needs `D·β ≤ 1/2` for the true degree bound `D = 5d²+1`;
and acceptance `≥ block/2` although `rejection_probability_le` gives
rejected/total `≤ 2e/(L+e)`, which is `≤ 2/101` at `L = 100d²`.
Taking `β' = 1/(2(5d²+1))` and `L = 100d²` (both free chain parameters,
same completion-chain family, `U = 2`) improves the constant by
`~64/11 * 99/50 ≈ 12x`: `1728·d⁵ → ~154·d⁵`. -/

/-- Saturated proposal probability for degree bound `D' = 5d²+1`. -/
noncomputable def fastBeta (d : ℕ) : ℝ := 1 / (2 * (5 * (d : ℝ)^2 + 1))

lemma fastBeta_pos (d : ℕ) : 0 < fastBeta d := by
  unfold fastBeta; positivity

lemma fastBeta_proposal (d : ℕ) :
    (5 * (d : ℝ)^2 + 1) * fastBeta d ≤ 1 / 2 := by
  have hpos : (0:ℝ) < 5 * (d:ℝ)^2 + 1 := by positivity
  unfold fastBeta
  rw [mul_one_div, div_le_iff₀ (show (0:ℝ) < 2 * (5 * (d:ℝ)^2 + 1) by positivity)]
  linarith only [hpos]

/-- Sharpened acceptance: at padding `L`, acceptance is at least a fraction
`(L-e)/(L+e)` of the block, `e = card I * card J` for the abstract block.
Nat form: `total * (L - e) ≤ accepted * (L + e)` whenever `e ≤ L`. -/
theorem accepted_ge_factor {I J : Type*} [Fintype I] [Fintype J]
    (R : Option I → ℕ) (P : Option J → ℕ)
    (D : Option I → Option J → ℤ) (hD : CompletionAdjustment.Bounds D) (L : ℕ)
    (heL : Fintype.card I * Fintype.card J ≤ L)
    (hr : ∀ p ∈ CompletionAdjustment.negative D, L ≤ R p.1)
    (hp : ∀ p ∈ CompletionAdjustment.negative D, L ≤ P p.2) :
    Fintype.card (Table R P) * (L - Fintype.card I * Fintype.card J) ≤
      Fintype.card {X : Table R P // ∀ i j, 0 ≤ (X.val i j : ℤ) + D i j} *
        (L + Fintype.card I * Fintype.card J) := by
  classical
  have hcount := Math115.ReferenceEdgeAcceptance.rejected_count_le_two R P D hD L hr hp
  have hpart := Math115.ReferenceEdgeAcceptance.rejected_add_accepted R P D
  simp only [OAI.ContingencyTables.CompletionTranslation.Accepted] at hpart ⊢
  have h1 : Fintype.card (Table R P) * (L - Fintype.card I * Fintype.card J) +
      Fintype.card (Table R P) * (2 * (Fintype.card I * Fintype.card J)) =
      Fintype.card (Table R P) * (L + Fintype.card I * Fintype.card J) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h2 : (Fintype.card {X : Table R P // ∀ i j, 0 ≤ (X.val i j : ℤ) + D i j} +
      Fintype.card {X : Table R P // ¬∀ i j, 0 ≤ (X.val i j : ℤ) + D i j}) *
        (L + Fintype.card I * Fintype.card J) =
      Fintype.card (Table R P) * (L + Fintype.card I * Fintype.card J) := by
    rw [add_comm] at hpart; rw [hpart]
  have h3 : Fintype.card (Table R P) * (L - Fintype.card I * Fintype.card J) =
      Fintype.card (Table R P) * (L + Fintype.card I * Fintype.card J) -
      Fintype.card (Table R P) * (2 * (Fintype.card I * Fintype.card J)) := by omega
  rw [Nat.add_mul] at h2
  omega

theorem between_accepted_ge_factor {I J : Type*} [Fintype I] [Fintype J]
    (R₀ R₁ : Option I → ℕ) (P₀ P₁ : Option J → ℕ)
    (h₁ : (∑ i, R₁ i) = ∑ j, P₁ j)
    (hD : Math115.CompletionAdjustment.Bounds
      (OAI.ContingencyTables.CompletionTranslation.between R₀ R₁ P₀ P₁)) (L : ℕ)
    (heL : Fintype.card I * Fintype.card J ≤ L)
    (hr : ∀ p ∈ Math115.CompletionAdjustment.negative
      (OAI.ContingencyTables.CompletionTranslation.between R₀ R₁ P₀ P₁), L ≤ R₀ p.1)
    (hp : ∀ p ∈ Math115.CompletionAdjustment.negative
      (OAI.ContingencyTables.CompletionTranslation.between R₀ R₁ P₀ P₁), L ≤ P₀ p.2) :
    Fintype.card (Table R₀ P₀) * (L - Fintype.card I * Fintype.card J) ≤
      Fintype.card (OAI.ContingencyTables.CompletionTranslation.Accepted R₀ P₀
        (OAI.ContingencyTables.CompletionTranslation.between R₀ R₁ P₀ P₁)) *
        (L + Fintype.card I * Fintype.card J) := by
  exact accepted_ge_factor R₀ P₀ _ hD L heL hr hp

/-- Physical reference-edge acceptance with factor `(L-e')/(L+e')` in reals,
`e' = (a+1)(b+1)` for the option block, `a*b ≤ d ≤ L` side conditions packaged
by the caller. Nat form first: `block * (L - e') ≤ accepted * (L + e')`. -/
theorem reference_edge_acceptance_factor_nat (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    (B : I → J → ℕ) (hB : ∀ i j, firstPaperSmall r c U i j = true → B i j = U)
    (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (heL : Fintype.card {i : LargeRows r U // i ≠ i₀} *
      Fintype.card {j : LargeColumns c U // j ≠ j₀} ≤ L)
    (hcap : ∀ z : PhysicalStates (firstPaperSmall r c U) B r c L, ∀ i j,
      firstPaperSmall r c U i j = false →
      (∑ k, residualRows (firstPaperSmall r c U) B r c L z k) ≤ B i j)
    (x y : PhysicalStates (firstPaperSmall r c U) B r c L)
    (hxy : physicalAdjacent r c U L B hB x y) :
    blockCount (referenceRows r c U L B i₀) (referenceColumns r c U L B j₀) x *
        (L - Fintype.card {i : LargeRows r U // i ≠ i₀} *
          Fintype.card {j : LargeColumns c U // j ≠ j₀}) ≤
      acceptedCount (referenceRows r c U L B i₀) (referenceColumns r c U L B j₀) x y *
        (L + Fintype.card {i : LargeRows r U // i ≠ i₀} *
          Fintype.card {j : LargeColumns c U // j ≠ j₀}) := by
  have hD := Math115.ReferenceEdgeAcceptance.physical_reference_adjustment_bounds
    r c U L B hB i₀ j₀ hcap x y hxy
  have h := between_accepted_ge_factor
    (referenceRows r c U L B i₀ x) (referenceRows r c U L B i₀ y)
    (referenceColumns r c U L B j₀ x) (referenceColumns r c U L B j₀ y)
    (reference_totals r c U L B i₀ j₀ y (hcap y)) hD L heL
    (fun p _ => reference_row_padding r c U L B i₀ j₀ x p.1)
    (fun p _ => reference_column_padding r c U L B i₀ j₀ x p.2)
  simpa only [blockCount, acceptedCount] using h

/-- Generalized completion-chain energy comparison with acceptance factor
`f = (L-e')/(L+e')` encoded as `block * (L-e') ≤ accepted * (L+e')`:
energy `≥ β (L-e') / (2Z (L+e')) * graphSum`. -/
theorem completionChain_energy_lower_factor {X I' J' : Type*} [Fintype X] [Nonempty X]
    [Fintype I'] [Fintype J']
    (R : X → Option I' → ℕ) (P : X → Option J' → ℕ)
    (htotal : ∀ x,(∑ i,R x i)=∑ j,P x j)
    (Adj : X → X → Prop) (hsym : ∀ x y,Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x,(Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D:ℝ)*β ≤ 1/2)
    (e' L : ℕ) (hL0 : 0 < L) (heL : e' ≤ L)
    (haccept : ∀ x y,Adj x y →
      (blockCount R P x:ℝ) * ((L:ℝ) - (e':ℕ)) ≤ (acceptedCount R P x y:ℝ) * ((L:ℝ) + (e':ℕ)))
    (H : X → ℝ) :
    β * ((L:ℝ) - (e':ℕ)) / (MetropolisChain.normalizer (fun z => (blockCount R P z:ℝ)) * ((L:ℝ) + (e':ℕ)))*
      ((∑ x,∑ y,if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*
        (H x-H y)^2 else 0)/2) ≤
      (completionChain R P htotal Adj hsym β hβ D hdegree hproposal).energy H := by
  classical
  let Z := MetropolisChain.normalizer (fun z => (blockCount R P z:ℝ))
  have hZ : 0 < Z := MetropolisChain.normalizer_pos _
    (fun z => by exact_mod_cast blockCount_pos R P htotal z)
  have hLpos : (0:ℝ) < (L:ℝ) + (e':ℕ) := by
    have hLr : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL0
    have her : (0:ℝ) ≤ ((e':ℕ):ℝ) := by positivity
    linarith
  have hterm (x y : X) :
      β * ((L:ℝ) - (e':ℕ)) / ((L:ℝ) + (e':ℕ)) *
        (if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*(H x-H y)^2 else 0) ≤
      if Adj x y then β*(acceptedCount R P x y:ℝ)*(H x-H y)^2 else 0 := by
    by_cases hxy : Adj x y
    · rw [if_pos hxy, if_pos hxy]
      have heLr : ((e':ℕ):ℝ) ≤ (L:ℝ) := by exact_mod_cast heL
      have hm : min (blockCount R P x:ℝ) (blockCount R P y:ℝ) * ((L:ℝ) - (e':ℕ)) ≤
          (acceptedCount R P x y:ℝ) * ((L:ℝ) + (e':ℕ)) :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans (haccept x y hxy)
      have hs := mul_le_mul_of_nonneg_right hm (sq_nonneg (H x - H y))
      have hs2 := mul_le_mul_of_nonneg_left hs hβ
      rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
      nlinarith only [hs2]
    · simp [hxy]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset X)) => hterm x y))
  simp_rw [← Finset.mul_sum] at hsum
  rw [completionChain_energy]
  have hb := div_le_div_of_nonneg_right hsum (show 0 ≤ 2*Z by positivity)
  have hZne : Z ≠ 0 := ne_of_gt hZ
  have hLne : ((L:ℝ) + (e':ℕ)) ≠ 0 := ne_of_gt hLpos
  have heq : β * ((L:ℝ) - (e':ℕ)) / (Z * ((L:ℝ) + (e':ℕ))) *
        ((∑ x,∑ y,if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*
          (H x-H y)^2 else 0)/2) =
      (β * ((L:ℝ) - (e':ℕ)) / ((L:ℝ) + (e':ℕ)) *
        (∑ x,∑ y,if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*
          (H x-H y)^2 else 0)) / (2 * Z) := by
    set S : ℝ := ∑ x,∑ y,if Adj x y then min (blockCount R P x:ℝ) (blockCount R P y:ℝ)*
      (H x-H y)^2 else 0 with hSdef
    field_simp [hZne, hLne]
  rw [heq]
  exact hb

/-! ## The fast chain: `U = 2`, `L = 100 d^2`, `β' = 1/(2(5d^2+1))` -/

noncomputable def fastRefChain (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (i₀ : LargeRows r 2) (j₀ : LargeColumns c 2) :
    FiniteChain (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :=
  completionChain
    (referenceRows r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) i₀)
    (referenceColumns r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) j₀)
    (fun z => reference_totals r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) i₀ j₀ z
      (physical_paper_capacity _ r c _ _ 2 dimension_le_allowance z))
    (physicalAdjacent r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (physicalAdjacent_symmetric r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (fastBeta (dimensionAllowance (I := I) (J := J)))
    (fastBeta_pos _).le
    (5 * (dimensionAllowance (I := I) (J := J))^2 + 1)
    (physicalAdjacent_degree_allowance r c 2 _ (capacity r c 2 _) (capacity_small r c 2 _))
    (show ((5 * (dimensionAllowance (I := I) (J := J))^2 + 1 : ℕ) : ℝ) *
        fastBeta (dimensionAllowance (I := I) (J := J)) ≤ 1 / 2 from by
      push_cast
      exact fastBeta_proposal _)

noncomputable def fastUnitChain (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))] :
    FiniteChain (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :=
  MetropolisChain.chain (fun _ => 1) (fun _ => by norm_num)
    (physicalAdjacent r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (physicalAdjacent_symmetric r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (fastBeta (dimensionAllowance (I := I) (J := J)))
    (fastBeta_pos _).le
    (5 * (dimensionAllowance (I := I) (J := J))^2 + 1)
    (physicalAdjacent_degree_allowance r c 2 _ (capacity r c 2 _) (capacity_small r c 2 _))
    (show ((5 * (dimensionAllowance (I := I) (J := J))^2 + 1 : ℕ) : ℝ) *
        fastBeta (dimensionAllowance (I := I) (J := J)) ≤ 1 / 2 from by
      push_cast
      exact fastBeta_proposal _)

/-- Selected fast chain at `U = 2`, `L = 100 d^2`, `β' = 1/(2(5d^2+1))`. -/
noncomputable def fastSelectedChain (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))] :
    FiniteChain (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :=
  if h : Nonempty (LargeRows r 2) ∧ Nonempty (LargeColumns c 2) then
    fastRefChain r c (Classical.choice h.1) (Classical.choice h.2)
  else fastUnitChain r c

/-- Stationary law of the fast reference branch (β'-independent). -/
lemma fastRefChain_pi (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (i₀ : LargeRows r 2) (j₀ : LargeColumns c 2)
    (z : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :
    (fastRefChain r c i₀ j₀).π z =
      weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) z / (∑ y, weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) y) := by
  have hw (y : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :=
    physical_weight_reference_block r c 2 _ (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      i₀ j₀ y (physical_paper_capacity _ r c _ _ 2 dimension_le_allowance y)
  change _ = hardMarginal _ _ _ _ _ _ / (∑ y, hardMarginal _ _ _ _ _ _)
  simp_rw [hw]
  rfl

lemma fastUnitChain_pi (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (z : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :
    (fastUnitChain r c).π z =
      1 / (Fintype.card (ReducedSmallChain.States r c 2
        (100 * (dimensionAllowance (I := I) (J := J))^2)) : ℝ) := by
  simp only [fastUnitChain, MetropolisChain.chain, FiniteChain.ofMoves,
    MetropolisChain.normalizer, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem fastUnitChain_pi_weight (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (hempty : IsEmpty (LargeRows r 2) ∨ IsEmpty (LargeColumns c 2))
    (z : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) :
    (fastUnitChain r c).π z =
      weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) z / (∑ y, weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) y) := by
  rw [fastUnitChain_pi]
  simp only [weight_eq_one r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) hempty, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

set_option maxHeartbeats 1600000 in
/-- Energy comparison for the fast reference branch at `U=2`, `L=100d²`:
`β'·(L-e')/(L+e')/Σw · graphEnergy ≤ energy`.  The acceptance hypothesis is
supplied in the exact form produced by
`reference_edge_acceptance_factor_nat` + cast. -/
theorem fastRefChain_energy_lower (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (i₀ : LargeRows r 2) (j₀ : LargeColumns c 2)
    (e' : ℕ) (heL : e' ≤ 100 * (dimensionAllowance (I := I) (J := J))^2)
    (hacc : ∀ x y, physicalAdjacent r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
        (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
        (capacity_small r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) x y →
      (blockCount (referenceRows r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
          (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) i₀)
        (referenceColumns r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
          (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) j₀) x : ℝ) *
        (((100 * (dimensionAllowance (I := I) (J := J))^2 : ℕ) : ℝ) - ((e' : ℕ) : ℝ)) ≤
      (acceptedCount (referenceRows r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
          (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) i₀)
        (referenceColumns r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
          (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)) j₀) x y : ℝ) *
        (((100 * (dimensionAllowance (I := I) (J := J))^2 : ℕ) : ℝ) + ((e' : ℕ) : ℝ)))
    (H : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) → ℝ) :
    fastBeta (dimensionAllowance (I := I) (J := J)) *
        (((100 * (dimensionAllowance (I := I) (J := J))^2 : ℕ) : ℝ) - ((e' : ℕ) : ℝ)) /
        ((∑ z, weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) z) *
          (((100 * (dimensionAllowance (I := I) (J := J))^2 : ℕ) : ℝ) + ((e' : ℕ) : ℝ))) *
      graphEnergy r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) H ≤
        (fastRefChain r c i₀ j₀).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let L := 100 * d^2
  let B := capacity r c 2 L
  let R := referenceRows r c 2 L B i₀
  let P := referenceColumns r c 2 L B j₀
  have hcap := physical_paper_capacity (firstPaperSmall r c 2) r c d L 2 dimension_le_allowance
  have hw (z : ReducedSmallChain.States r c 2 L) : weight r c 2 L z = (blockCount R P z : ℝ) :=
    physical_weight_reference_block r c 2 L B i₀ j₀ z (hcap z)
  have hacc' : ∀ x y, physicalAdjacent r c 2 L B (capacity_small r c 2 L) x y →
      (blockCount R P x : ℝ) * ((L : ℝ) - ((e' : ℕ) : ℝ)) ≤
        (acceptedCount R P x y : ℝ) * ((L : ℝ) + ((e' : ℕ) : ℝ)) := by
    intro x y hxy
    have h := hacc x y hxy
    dsimp only [L, R, P, B]
    push_cast
    push_cast at h
    exact h
  have hh := completionChain_energy_lower_factor R P
    (fun z => reference_totals r c 2 L B i₀ j₀ z (hcap z))
    (physicalAdjacent r c 2 L B (capacity_small r c 2 L))
    (physicalAdjacent_symmetric r c 2 L B (capacity_small r c 2 L))
    (fastBeta d) (fastBeta_pos d).le
    (5 * d^2 + 1)
    (physicalAdjacent_degree_allowance r c 2 L B (capacity_small r c 2 L))
    (show ((5 * d^2 + 1 : ℕ) : ℝ) * fastBeta d ≤ 1 / 2 from by
      push_cast; exact fastBeta_proposal d)
    e' L (Nat.mul_pos (by norm_num) (pow_pos (show 0 < d by dsimp [d, dimensionAllowance]; omega) 2)) heL hacc' H
  have hE := fullEnergy_physical_eq r c 2 L B (capacity_small r c 2 L) H
  change graphEnergy r c 2 L H = (∑ x, ∑ y,
    if physicalAdjacent r c 2 L B (capacity_small r c 2 L) x y then
      min (weight r c 2 L x) (weight r c 2 L y) * (H x - H y)^2 else 0) / 2 at hE
  rw [hE]
  simp_rw [hw]
  have hnorm : MetropolisChain.normalizer (fun z => (blockCount R P z : ℝ)) =
      ∑ z, (blockCount R P z : ℝ) := rfl
  rw [hnorm] at hh
  have hsumw : (∑ z, weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) z) =
      ∑ z, (blockCount R P z : ℝ) := by
    apply Finset.sum_congr rfl
    intro z _
    exact hw z
  rw [hsumw]
  exact hh

/-- Energy identity for the fast unit branch (β' in place of smallProposal). -/
theorem fastUnitChain_energy (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (hempty : IsEmpty (LargeRows r 2) ∨ IsEmpty (LargeColumns c 2))
    (H : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) → ℝ) :
    (fastUnitChain r c).energy H =
      (fastBeta (dimensionAllowance (I := I) (J := J)) /
        (∑ z, weight r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) z)) *
      graphEnergy r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) H := by
  have he := MetropolisChain.unit_chain_energy
    (physicalAdjacent r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (physicalAdjacent_symmetric r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)
      (capacity r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))
      (capacity_small r c 2 _))
    (fastBeta (dimensionAllowance (I := I) (J := J)))
    (fastBeta_pos _).le
    (5 * (dimensionAllowance (I := I) (J := J))^2 + 1)
    (physicalAdjacent_degree_allowance r c 2 _ (capacity r c 2 _) (capacity_small r c 2 _))
    (show ((5 * (dimensionAllowance (I := I) (J := J))^2 + 1 : ℕ) : ℝ) *
        fastBeta (dimensionAllowance (I := I) (J := J)) ≤ 1 / 2 from by
      push_cast
      exact fastBeta_proposal _) H
  rw [graphEnergy_empty r c 2 _ hempty H]
  simpa only [fastUnitChain, ReducedSmallChain.States,
    weight_eq_one r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) hempty,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using he

lemma fastBeta_recip_le (d : ℕ) (hd : 11 ≤ d) :
    1 / fastBeta d ≤ 11 * (d : ℝ)^2 := by
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  unfold fastBeta
  rw [one_div_div]
  nlinarith only [sq_nonneg ((d : ℝ) - 11), hdR]

set_option maxHeartbeats 1600000 in
/-- Reference-branch Poincaré for the fast chain at `U=2`, `L=100d²`,
`β'=1/(2(5d²+1))`: coefficient `K/(β' f) ≤ 152 d^5` with
`K ≤ (27/32)d³2⁴`, `1/β' ≤ 11d²`, `1/f ≤ 101/99` (`e'=ab≤d`, `L=100d²`). -/
theorem fastRefChain_poincare (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (i₀ : LargeRows r 2) (j₀ : LargeColumns c 2)
    (H : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) → ℝ) :
    (fastRefChain r c i₀ j₀).variance H ≤
      (152 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (fastRefChain r c i₀ j₀).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let L := 100 * d^2
  let B := capacity r c 2 L
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd11
  have hp : Fintype.card (Cells (firstPaperSmall r c 2)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c 2)).trans dimension_le_allowance
  have hK := refinedConstant_le_const2_opt (Fintype.card (Cells (firstPaperSmall r c 2))) d hd11 hp
  have hKnn : 0 ≤ refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 :=
    refinedConstant_nonnegative _ _
  set e' := Fintype.card {i : LargeRows r 2 // i ≠ i₀} * Fintype.card {j : LargeColumns c 2 // j ≠ j₀} with he'_def
  have he'_le_d : e' ≤ d := nonreference_product_le_allowance r c 2 i₀ j₀
  have he'_le_L : e' ≤ L := by
    have hd1 : 1 ≤ d := by omega
    dsimp only [L]
    nlinarith only [he'_le_d, hd1, sq_nonneg (d : ℝ)]
  have hcap : ∀ z : PhysicalStates (firstPaperSmall r c 2) B r c L, ∀ i j,
      firstPaperSmall r c 2 i j = false →
      (∑ k, residualRows (firstPaperSmall r c 2) B r c L z k) ≤ B i j :=
    fun z => physical_paper_capacity _ r c _ _ 2 dimension_le_allowance z
  have hacc : ∀ x y, physicalAdjacent r c 2 L B (capacity_small r c 2 L) x y →
      (blockCount (referenceRows r c 2 L B i₀) (referenceColumns r c 2 L B j₀) x : ℝ) *
        ((L : ℝ) - ((e' : ℕ) : ℝ)) ≤
      (acceptedCount (referenceRows r c 2 L B i₀) (referenceColumns r c 2 L B j₀) x y : ℝ) *
        ((L : ℝ) + ((e' : ℕ) : ℝ)) := by
    intro x y hxy
    have hnat := reference_edge_acceptance_factor_nat r c 2 L B (capacity_small r c 2 L)
      i₀ j₀ he'_le_L hcap x y hxy
    have hcast : ((blockCount (referenceRows r c 2 L B i₀) (referenceColumns r c 2 L B j₀) x *
        (L - e') : ℕ) : ℝ) ≤
      ((acceptedCount (referenceRows r c 2 L B i₀) (referenceColumns r c 2 L B j₀) x y *
        (L + e') : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub he'_le_L] at hcast
    exact hcast
  have henergy_lb := fastRefChain_energy_lower r c i₀ j₀ e' he'_le_L hacc H
  have hv : variance (weight r c 2 L) H ≤
      refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 * graphEnergy r c 2 L H :=
    state_variance_refined r c 2 L (by norm_num) H
  have hβ' : 0 < fastBeta d := fastBeta_pos d
  have hfpos : (0:ℝ) < ((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ)) := by
    apply div_pos _ (by positivity)
    have heR : ((e':ℕ):ℝ) ≤ (L:ℝ) := by exact_mod_cast he'_le_L
    have hLpos : (0:ℝ) < (L:ℝ) := by dsimp only [L]; positivity
    -- need strict: L-e' > 0 since e' ≤ d < 100d² = L for d ≥ 11
    have heR2 : ((e':ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast he'_le_d
    have hLR : ((L:ℕ):ℝ) = 100 * (d:ℝ)^2 := by dsimp [L]; push_cast; ring
    nlinarith only [heR2, hLR, hdR]
  have hβeff : (0:ℝ) < 2 * fastBeta d * (((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ))) :=
    mul_pos (mul_pos (by norm_num) hβ') hfpos
  have he_form : (2 * fastBeta d * (((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ)))) /
        (2 * (∑ z, weight r c 2 L z)) * graphEnergy r c 2 L H ≤
      (fastRefChain r c i₀ j₀).energy H := by
    have h := henergy_lb
    convert h using 1
    field_simp
    ring
  have hpoin := chain_poincare_of_weighted_graph (fastRefChain r c i₀ j₀) (weight r c 2 L) H
    (weight_positive r c 2 L) (fun z => fastRefChain_pi r c i₀ j₀ z)
    (graphEnergy r c 2 L H) (refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2)
    (2 * fastBeta d * (((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ)))) hKnn hβeff hv he_form
  refine hpoin.trans (mul_le_mul_of_nonneg_right ?_ ((fastRefChain r c i₀ j₀).energy_nonneg H))
  have hKle : refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 ≤
      (27 / 2 : ℝ) * (d:ℝ)^3 := by nlinarith only [hK]
  have hrecip : 1 / fastBeta d ≤ 11 * (d:ℝ)^2 := fastBeta_recip_le d hd11
  have hf_le : ((((L:ℝ)) + ((e':ℕ):ℝ)) / ((L:ℝ) - ((e':ℕ):ℝ))) ≤ 101 / 99 := by
    have heR : ((e':ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast he'_le_d
    have hLR : ((L:ℕ):ℝ) = 100 * (d:ℝ)^2 := by dsimp [L]; push_cast; ring
    have h121 : (121 : ℝ) ≤ (d : ℝ)^2 := by
      have h1 : (11 : ℝ)^2 ≤ (d : ℝ)^2 := by gcongr
      nlinarith only [h1]
    have hden : (0:ℝ) < ((L:ℝ)) - ((e':ℕ):ℝ) := by nlinarith only [hLR, heR, h121, hdR]
    rw [div_le_iff₀ hden]
    nlinarith only [hLR, heR, h121, hdR]
  have hpos2 : (0:ℝ) ≤ (d:ℝ)^5 := by positivity
  have hcoeff : 2 * refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 /
      (2 * fastBeta d * (((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ)))) ≤ 152 * (d:ℝ)^5 := by
    have heq : 2 * refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 /
        (2 * fastBeta d * (((L:ℝ) - ((e':ℕ):ℝ)) / (((L:ℝ)) + ((e':ℕ):ℝ)))) =
        refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 *
          (1 / fastBeta d) * ((((L:ℝ)) + ((e':ℕ):ℝ)) / ((L:ℝ) - ((e':ℕ):ℝ))) := by
      field_simp [ne_of_gt hβ', ne_of_gt hfpos]
    rw [heq]
    calc
      refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 *
          (1 / fastBeta d) * ((((L:ℝ)) + ((e':ℕ):ℝ)) / ((L:ℝ) - ((e':ℕ):ℝ)))
          ≤ ((27 / 2 : ℝ) * (d:ℝ)^3) * (11 * (d:ℝ)^2) * (101 / 99) := by
        have hstep1 : refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 *
            (1 / fastBeta d) ≤ ((27 / 2 : ℝ) * (d:ℝ)^3) * (11 * (d:ℝ)^2) :=
          mul_le_mul hKle hrecip (by
            unfold fastBeta
            positivity) (by positivity)
        have hstep2 : (0:ℝ) ≤ refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 *
            (1 / fastBeta d) :=
          mul_nonneg hKnn (by
            unfold fastBeta
            positivity)
        have hstep3 : (0:ℝ) ≤ ((27 / 2 : ℝ) * (d:ℝ)^3) * (11 * (d:ℝ)^2) := by positivity
        exact mul_le_mul hstep1 hf_le
          (div_nonneg (by
            have h1 : (0:ℝ) ≤ (L:ℝ) := by dsimp only [L]; positivity
            have h2 : (0:ℝ) ≤ ((e':ℕ):ℝ) := by positivity
            linarith) (by
            have heR : ((e':ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast he'_le_d
            have hLR : ((L:ℕ):ℝ) = 100 * (d:ℝ)^2 := by dsimp [L]; push_cast; ring
            have hden : (0:ℝ) < ((L:ℝ)) - ((e':ℕ):ℝ) := by nlinarith only [hLR, heR, hdR]
            exact hden.le)) hstep3
      _ ≤ 152 * (d:ℝ)^5 := by nlinarith only [hpos2]
  exact hcoeff

/-- Unit-branch Poincaré for the fast chain: coefficient `K/β' ≤ 152 d^5`
(no acceptance factor, exact energy identity). -/
theorem fastUnitChain_poincare (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (hempty : IsEmpty (LargeRows r 2) ∨ IsEmpty (LargeColumns c 2))
    (H : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) → ℝ) :
    (fastUnitChain r c).variance H ≤
      (152 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (fastUnitChain r c).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let L := 100 * d^2
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  have hp : Fintype.card (Cells (firstPaperSmall r c 2)) ≤ d :=
    (small_card_le_dimension (firstPaperSmall r c 2)).trans dimension_le_allowance
  have hK := refinedConstant_le_const2_opt (Fintype.card (Cells (firstPaperSmall r c 2))) d hd11 hp
  have hKle : refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 ≤
      (27 / 2 : ℝ) * (d:ℝ)^3 := by nlinarith only [hK]
  have hKnn : 0 ≤ refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 :=
    refinedConstant_nonnegative _ _
  have hrecip : 1 / fastBeta d ≤ 11 * (d:ℝ)^2 := fastBeta_recip_le d hd11
  have hZ : 0 < ∑ z, weight r c 2 L z :=
    Finset.sum_pos (fun z _ => weight_positive r c 2 L z) Finset.univ_nonempty
  have hv : variance (weight r c 2 L) H ≤
      refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 * graphEnergy r c 2 L H :=
    state_variance_refined r c 2 L (by norm_num) H
  rw [chain_variance_eq (fastUnitChain r c) (weight r c 2 L) H (fastUnitChain_pi_weight r c hempty)]
  calc
    _ ≤ (refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 * graphEnergy r c 2 L H) /
        (∑ z, weight r c 2 L z) :=
      div_le_div_of_nonneg_right hv hZ.le
    _ = (refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 / fastBeta d) *
        (fastUnitChain r c).energy H := by
      rw [fastUnitChain_energy r c hempty H]
      dsimp only [d, L]
      field_simp [ne_of_gt (fastBeta_pos _), ne_of_gt hZ]
    _ ≤ (152 * (d:ℝ)^5) * (fastUnitChain r c).energy H := by
      apply mul_le_mul_of_nonneg_right _ ((fastUnitChain r c).energy_nonneg H)
      have heq : refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 / fastBeta d =
          refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 * (1 / fastBeta d) := by
        rw [div_eq_mul_one_div]
      rw [heq]
      calc
        refinedConstant (Fintype.card (Cells (firstPaperSmall r c 2))) 2 * (1 / fastBeta d)
            ≤ ((27 / 2 : ℝ) * (d:ℝ)^3) * (11 * (d:ℝ)^2) :=
          mul_le_mul hKle hrecip (by
            unfold fastBeta
            positivity) (by positivity)
        _ ≤ 152 * (d:ℝ)^5 := by
          have hnn : (0:ℝ) ≤ (d:ℝ)^5 := by positivity
          nlinarith only [hnn]

/-- Selected fast chain Poincaré at `U=2`, `L=100d²`, `β'=1/(2(5d²+1))`:
`variance ≤ 152 d^5 · energy`. -/
theorem fastSelectedChain_poincare (r : I → ℕ) (c : J → ℕ)
    [Nonempty (ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2))]
    (H : ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2) → ℝ) :
    (fastSelectedChain r c).variance H ≤
      (152 * (dimensionAllowance (I := I) (J := J) : ℝ)^5) *
        (fastSelectedChain r c).energy H := by
  unfold fastSelectedChain
  split_ifs with h
  · exact fastRefChain_poincare r c (Classical.choice h.1) (Classical.choice h.2) H
  · exact fastUnitChain_poincare r c
      (ReducedAllSmallChain.missing_reference_empty r c 2 h) H

/-- The fast ideal states at `U = 2`, `L = 100 d^2`. -/
abbrev FastStates (r : I → ℕ) (c : J → ℕ) :=
  ReducedSmallChain.States r c 2 (100 * (dimensionAllowance (I := I) (J := J))^2)

noncomputable def fastFeasibleChain (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) : FiniteChain (FastStates r c) := by
  letI := PhysicalStateNonempty.states_nonempty r c 2
    (100 * (dimensionAllowance (I := I) (J := J))^2) htotal
  exact fastSelectedChain r c


