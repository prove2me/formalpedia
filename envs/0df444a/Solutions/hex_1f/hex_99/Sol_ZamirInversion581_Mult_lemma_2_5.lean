-- Prove2me | solution 1 for ZamirInversion581.Mult.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:25:02.118055+00:00
-- url     : https://prove2.me/submissions/378127a4-a39d-4311-bdcd-ebe7e9918da6

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_da.hex_db.Def_ZamirInversion581_Mult_Machine
import Definitions.hex_46.hex_b9.Def_ZI581_AMPL

set_option autoImplicit false

open ZamirInversion581.Mult

set_option maxRecDepth 100000 in
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (n : ℕ) (ε δ : ℝ) (I : InversionOracle F) (s r d : ℕ),
            0 < ε → 0 < δ → δ < 1 / 2 →
            (8 / ε) * Real.log (3 / δ) ≤ (s : ℝ) →
            192 / (ε * δ) ≤ (Fintype.card F : ℝ) ^ (2 * r) →
            3 * (s : ℝ) / δ ≤ (Fintype.card F : ℝ) ^ d →
            ε ≤ inverterSuccess I n →
            ∃ N : ℕ,
              (∀ X : Matrix (Fin n) (Fin n) F,
                ∀ σ ∈ (run n I P N (invInput n [n, s, r, d] X)).support,
                  σ.status ≠ .running ∧
                  σ.calls n ≤ s ∧
                  (∀ m, m ≠ n → σ.calls m = 0) ∧
                  (σ.ops : ℝ) ≤ c * (s : ℝ) *
                    (1 + (n : ℝ) ^ 2 * r + (n : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) ^ 3 +
                      (d : ℝ) * (n : ℝ) ^ 2)) ∧
              1 - δ ≤ unifMean fun X : Matrix.GeneralLinearGroup (Fin n) F =>
                outputProb n I P (invInput n [n, s, r, d] (X : Matrix (Fin n) (Fin n) F)) N
                  ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
  ZamirInversion581.Mult.ZI.l25_thm
