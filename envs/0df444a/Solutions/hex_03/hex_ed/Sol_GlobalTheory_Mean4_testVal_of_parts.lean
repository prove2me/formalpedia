-- Prove2me | solution 1 for GlobalTheory.Mean4.testVal_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:14:12.224276+00:00
-- url     : https://prove2.me/submissions/37f4cf49-db3b-4d90-b690-7043832c3cdf

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_fd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqEmptyAddSumOfPrimeIncrements
import Theorems.hex_7f.hex_24.Thm_GlobalTheory_Mean4_eq_empty_add_sum_of_prime_increments
import Theorems.hex_7c.hex_09.Thm_GlobalTheory_Mean4_prime_of_mem_setB_testVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ∀ (Sg : Finset ℕ → ℝ → ℝ) (BC r : ℝ), LimFam Φ → (∀ B : ℝ, 2 ≤ B → ∀ᶠ R in atTop, Y.arDeg (setB Y B) R (testF Y) = Y.vol * BC + Sg (setB Y B) R) → hh (testF Y) = BC - testI Y → Tendsto (Sg ∅) atTop (𝓝 (-2 * r * Y.vol * testI Y)) → (∀ (T : Finset ℕ) (p : ℕ) (R : ℝ), p.Prime → p ∉ T → (∀ q ∈ T, q.Prime) → Sg (insert p T) R - Sg T R = (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) * (2 * Y.vol * testI Y)) → TestVal Φ hh r := by
  intro D Y Φ hh Sg BC r hlim hdec hhh h0 hstep B hB
  have hsum : ∀ R : ℝ, Sg (setB Y B) R = Sg ∅ R +
      ∑ p ∈ setB Y B, (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) * (2 * Y.vol * testI Y) := fun R =>
    eq_empty_add_sum_of_prime_increments (fun T => Sg T R) _ (fun T p a b c => hstep T p R a b c) _
      (prime_of_mem_setB_testVal Y B)
  have h1 := hlim B hB (testF Y)
  have h2 : Tendsto (fun R : ℝ => Y.arDeg (setB Y B) R (testF Y)) atTop
      (𝓝 (Y.vol * BC + (-2 * r * Y.vol * testI Y +
        ∑ p ∈ setB Y B, (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) * (2 * Y.vol * testI Y)))) := by
    refine ((h0.add_const _).const_add _).congr' ?_
    filter_upwards [hdec B hB] with R hR
    rw [hR, hsum R]
  rw [tendsto_nhds_unique h1 h2, hhh, ← Finset.sum_mul]
  ring
end GlobalTheory.Mean4
