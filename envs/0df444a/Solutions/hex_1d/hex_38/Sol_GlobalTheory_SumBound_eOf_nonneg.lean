-- Prove2me | solution 1 for GlobalTheory.SumBound.eOf_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:15:13.882288+00:00
-- url     : https://prove2.me/submissions/87c0b5c1-0c85-4d42-bbd4-da0053003358

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglogStatement
import Definitions.hex_f8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedPrimeLogSumOscillationBoundLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.SumBound
open Finset
theorem solution (F N k m : ℕ) (Mb Sm : ℝ) (vd : ℕ → ℝ) (M : ℕ) (S₀ R : Finset ℕ) (hMb : 0 ≤ Mb) (hSm : 0 ≤ Sm)
    (hvd : ∀ q, 0 ≤ vd q) (p : ℕ) (hp : p.Prime) : 0 ≤ eOf F N k m Mb Sm vd M S₀ R p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hF : (0:ℝ) ≤ F := Nat.cast_nonneg _
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  unfold eOf
  split_ifs with h1 h2 h3 h4
  · exact le_refl _
  · have := hvd p
    positivity
  · positivity
  · have hM : (p:ℝ) ≤ M := by exact_mod_cast not_lt.mp h1
    have hl : 0 ≤ Real.logb p M := Real.logb_nonneg (by linarith) (by linarith)
    unfold eSmall
    positivity
  · positivity
