-- Prove2me | Definitions.hex_2e.hex_45.Def_RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreePsiLink
-- name    : RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreePsiLink
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:20.434051+00:00
-- url     : https://prove2.me/theorems/2e45b51b-b920-528d-9eab-d651d1c2e673
-- title:
--   Lost Notebook formalization support module PartIII.Chapter09.Entry_9_4_2_CircularThreePsiLink
-- statement:
--   Support module `RNotes.PartIII.Chapter09.Entry_9_4_2_CircularThreePsiLink` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter09.Entry_9_4_2_CircularThreePsiLink of the rnote repository at 0b235231.

import Definitions.hex_d2.hex_01.Def_RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreeCore

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
UNCOMPILED RNOTE-942 follow-on candidate.
Install the preceding core at RNotes/PartIII/Chapter09/CircularThreeCore.lean.
This file proves the exact one-variable specialization needed by the quartic
three-dissection route, without assuming the missing quartic identity.
-/

namespace RNotes.PartIII.Chapter09.CircularThreeCore

open RNotes
open scoped BigOperators

theorem thetaTerm_q_one_nat (q : ℂ) (n : ℕ) :
    ramanujanThetaTerm q 1 (n : ℤ) = psiTerm q n := by
  simp [ramanujanThetaTerm, psiTerm]

theorem thetaTerm_q_one_negSucc (q : ℂ) (n : ℕ) :
    ramanujanThetaTerm q 1 (-((n + 1 : ℕ) : ℤ)) = psiTerm q n := by
  have he : thetaForwardExponent (-((n + 1 : ℕ) : ℤ)) = n * (n + 1) / 2 := by
    unfold thetaForwardExponent
    have h : (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [h]; omega
  unfold ramanujanThetaTerm; rw [he]; simp [psiTerm]

theorem thetaF_q_one (q : ℂ) (hq : qDisk q) : thetaF q 1 = 2 * psi q := by
  have hs := (psi_summable q hq).hasSum
  have hp : HasSum (fun n : ℕ => ramanujanThetaTerm q 1 (n : ℤ)) (psi q) :=
    HasSum.congr_fun hs fun n => thetaTerm_q_one_nat q n
  have hn : HasSum
      (fun n : ℕ => ramanujanThetaTerm q 1 (-((n + 1 : ℕ) : ℤ))) (psi q) :=
    HasSum.congr_fun hs fun n => thetaTerm_q_one_negSucc q n
  have ht : HasSum (ramanujanThetaTerm q 1) (psi q + psi q) :=
    hp.of_nat_of_neg_add_one (by simpa using hn)
  calc
    thetaF q 1 = psi q + psi q := ht.tsum_eq
    _ = 2 * psi q := by ring

theorem thetaF_one_q (q : ℂ) (hq : qDisk q) : thetaF 1 q = 2 * psi q := by
  have hswap : thetaF 1 q = thetaF q 1 := by
    change (∑' n : ℤ, ramanujanThetaTerm 1 q n) =
      ∑' n : ℤ, ramanujanThetaTerm q 1 n
    calc
      _ = ∑' n : ℤ, ramanujanThetaTerm 1 q (-n) :=
        ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm 1 q)).symm
      _ = _ := tsum_congr fun n => ramanujanThetaTerm_swap_neg 1 q n
  rw [hswap, thetaF_q_one q hq]

/-- This is a specialization of the independently proved circular identity,
not an assumption about the cubic theta function. -/
theorem hexTheta_mul_psi (q : ℂ) (hq : qDisk q) :
    hexTheta q * psi q =
      thetaF q (q ^ 2) ^ 3 + 4 * q * psi (q ^ 3) ^ 3 := by
  have hq3 : qDisk (q ^ 3) := by
    change ‖q ^ 3‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hdom : thetaDomain q 1 := by simpa [thetaDomain, qDisk] using hq
  have hc := circular_three_eq_hexTheta q 1 hdom
  have hswap : thetaF (q ^ 2) q = thetaF q (q ^ 2) := by
    change (∑' n : ℤ, ramanujanThetaTerm (q ^ 2) q n) =
      ∑' n : ℤ, ramanujanThetaTerm q (q ^ 2) n
    calc
      _ = ∑' n : ℤ, ramanujanThetaTerm (q ^ 2) q (-n) :=
        ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm (q ^ 2) q)).symm
      _ = _ := tsum_congr fun n => ramanujanThetaTerm_swap_neg (q ^ 2) q n
  simp only [one_pow, mul_one, one_mul] at hc
  rw [hswap, thetaF_one_q (q ^ 3) hq3, thetaF_q_one q hq] at hc
  linear_combination (norm := ring_nf) (- (1 / 2 : ℂ)) * hc

end RNotes.PartIII.Chapter09.CircularThreeCore


