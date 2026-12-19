-- Prove2me | solution 1 for MultidimBFM.theorem_4_7_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:22.990796+00:00
-- url     : https://prove2.me/submissions/fbe198ad-7c8d-4931-9b69-98d12be501bf

import Theorems.hex_37.hex_8a.Thm_MultidimBFM_theorem_4_7_v2_mech
import Theorems.hex_dd.hex_0c.Thm_MultidimBFM_theorem_4_7_v2_poly

open MultidimBFM SantaClausNSW.MaxMin in
theorem solution :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (xsel : Split k → Profile n k → Finset (Fin n) → ℝ), IsBFInExpSel owner C v B (1 / 2) xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v B xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v B xsel) pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ,
        (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).IsBFInExpectation
          owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSplitLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay) c) :=
  ⟨MultidimBFM.theorem_4_7_v2_mech, MultidimBFM.theorem_4_7_v2_poly⟩
