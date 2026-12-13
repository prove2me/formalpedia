-- Prove2me | Definitions.hex_f9.hex_d5.Def_CMath115IdealRepairRefinement
-- name    : CMath115IdealRepairRefinement
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:59:18.971648+00:00
-- url     : https://prove2.me/theorems/f9d53f81-5491-575a-8027-910836ad3f13
-- title:
--   Contingency CMath115IdealRepairRefinement
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_2f.hex_7f.Def_CMath115PhysicalRepairRefinement
import Definitions.hex_7f.hex_7b.Def_CMath115IdealOracleScales
/-
SPDX-License-Identifier: Apache-2.0
Refined repair coefficients at the ideal-only U=5*d^3,L=3*d scales.
This changes no dense finite-bit compatibility or runtime claim.
-/

namespace Math115.IdealRepairRefinement

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open CompletionCounts SmallGraphProfiles Math115.IdealOracleScales
open scoped BigOperators Classical

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem referenceChain_poincare_d17_refined (r : I → ℕ) (c : J → ℕ) [Nonempty (IdealStates r c)]
    (i₀ : LargeRows r (cutoff (I := I) (J := J)))
    (j₀ : LargeColumns c (cutoff (I := I) (J := J))) (H : IdealStates r c → ℝ) :
    (referenceChain r c i₀ j₀).variance H ≤
      ((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (referenceChain r c i₀ j₀).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 1 ≤ d := by dsimp [d, dimensionAllowance]; omega
  have h := PhysicalRepairRefinement.chain_poincare_polynomial_refined r c (idealU d) (idealL d) i₀ j₀
    (threshold_at_least_two d hd) (padding_at_least_three_dimension d) H
  change (ReducedSmallChain.chain r c (idealU d) (idealL d) i₀ j₀).variance H ≤
    ((128 * 5^4 : ℝ) * (d : ℝ)^17) *
      (ReducedSmallChain.chain r c (idealU d) (idealL d) i₀ j₀).energy H
  convert h using 1
  unfold idealU
  push_cast
  ring

theorem selectedChain_poincare_d17_refined (r : I → ℕ) (c : J → ℕ) [Nonempty (IdealStates r c)]
    (H : IdealStates r c → ℝ) :
    (selectedChain r c).variance H ≤
      ((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (selectedChain r c).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 1 ≤ d := by dsimp [d, dimensionAllowance]; omega
  have h := PhysicalRepairRefinement.selectedChain_poincare_polynomial_refined r c (idealU d) (idealL d)
    (threshold_at_least_two d hd) (padding_at_least_three_dimension d) H
  change (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).variance H ≤
    ((128 * 5^4 : ℝ) * (d : ℝ)^17) *
      (ReducedAllSmallChain.selectedChain r c (idealU d) (idealL d)).energy H
  convert h using 1
  unfold idealU
  push_cast
  ring

theorem feasibleChain_poincare_d17_refined (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ) :
    (feasibleChain r c htotal).variance H ≤
      ((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (feasibleChain r c htotal).energy H := by
  letI := PhysicalStateNonempty.states_nonempty r c (cutoff (I := I) (J := J))
    (padding (I := I) (J := J)) htotal
  exact selectedChain_poincare_d17_refined r c H

/-- The actual unit branch at the same ideal-only scales has coefficient
40000*d^17, using its exact energy identity. -/
theorem unitChain_poincare_d17_refined (r : I → ℕ) (c : J → ℕ) [Nonempty (IdealStates r c)]
    (hempty : IsEmpty (LargeRows r (cutoff (I := I) (J := J))) ∨
      IsEmpty (LargeColumns c (cutoff (I := I) (J := J)))) (H : IdealStates r c → ℝ) :
    (ReducedAllSmallChain.unitChain r c (cutoff (I := I) (J := J))
      (padding (I := I) (J := J))).variance H ≤
      ((64 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
        (ReducedAllSmallChain.unitChain r c (cutoff (I := I) (J := J))
          (padding (I := I) (J := J))).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 1 ≤ d := by dsimp [d, dimensionAllowance]; omega
  have h := PhysicalRepairRefinement.unitChain_poincare_polynomial_refined r c
    (idealU d) (idealL d) hempty (threshold_at_least_two d hd) H
  change (ReducedAllSmallChain.unitChain r c (idealU d) (idealL d)).variance H ≤
    ((64 * 5^4 : ℝ) * (d : ℝ)^17) *
      (ReducedAllSmallChain.unitChain r c (idealU d) (idealL d)).energy H
  convert h using 1
  unfold idealU
  push_cast
  ring

end Math115.IdealRepairRefinement


