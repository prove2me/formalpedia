-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:24:16.46522+00:00
-- url     : https://prove2.me/submissions/281b7069-324f-4ebd-971c-b78360e08d61

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_db.hex_d5.Def_RamanujanLostNotebook_PartI_ch03_ch03LambertTerm
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1e.hex_e6.Def_RNotes_PartI_Chapter03_Entry_3_2_6
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_6`

Title: Lambert series and the Rogers fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.6, p. 88.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_6.quintic_plus_lambert` (scalar form with rnote `F`); approximant form `RNotes.PartI.Chapter03.Entry_3_2_6.entry_3_2_6`; statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: rnote writes `(1 / (q * F q ^ 5) + q * F q ^ 5)`, the node `(v + 1 / v)` with `v = q * ch03RRF q ^ 5` (add_comm), and `A / B` grouping (ring).
Difference: node right side `1 + 6 * ∑' n, ch03LambertTerm q 5 n` versus rnote `rhs q` with `(5 : ℂ)` where the platform has `((5 : ℕ) : ℂ)`.
Difference: extra conjuncts: `Summable (ch03LambertTerm q 5)`, `ch03RRConverges q`, `v ≠ 0`, `eulerF q ≠ 0`, two `Multipliable` facts.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open RNotes.PartI.Chapter03 (F G H fm)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02.ProductDerivative
  (weightedLambertTerm weightedLambertTerm_summable)

-- At depth n+1 the initial exceptional value B_{-1}=0 has
-- already disappeared from the four-component state.
private theorem entry326_continuants (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero =>
      norm_num [ch03Continuants, K]
  | succ n ih =>
      change
        (((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.1),
         ((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.1)) =
        ((K q 0 (n + 1 + 1), K q 0 (n + 1 + 2)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      rw [ih]
      simp only [K_step q 0 (n + 1), K_step q 1 n, Nat.zero_add,
        show 1 + n + 1 = n + 1 + 1 by omega]

private theorem entry326_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      K q 1 n / K q 0 (n + 1) := by
  cases n with
  | zero =>
      simp [ch03Convergent, ch03Continuants, K]
  | succ n =>
      unfold ch03Convergent
      rw [entry326_continuants q n]

private theorem entry326_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (nhds (H q / G q)) := by
  have hf : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => K q 1 n / K q 0 (n + 1)) := by
    funext n
    exact entry326_convergent q n
  rw [hf]
  simpa only [K_eq_rrPolyH, K_eq_rrPoly] using schur_quotient_tendsto q hq

private theorem entry326_RRF_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = F q := by
  classical
  rw [F_eq_H_div_G q hq]
  unfold ch03RRF ch03SequenceValue
  have he : ∃ z : ℂ, Tendsto (ch03Convergent (fun k : ℕ => q ^ k))
      atTop (nhds z) := ⟨H q / G q, entry326_tendsto q hq⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) (entry326_tendsto q hq)

private theorem entry326_converges (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q := by
  unfold ch03RRConverges
  rw [entry326_RRF_eq q hq, F_eq_H_div_G q hq]
  exact entry326_tendsto q hq

private theorem entry326_euler_eq (z : ℂ) :
    eulerF z = fm z := rfl

private theorem entry326_lambert_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (ch03LambertTerm q 5) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs1 := weightedLambertTerm_summable 1 1 (by decide) (by decide) hq
  have hs5 := weightedLambertTerm_summable 1 1 (by decide) (by decide) h5
  have hs : Summable (fun n : ℕ =>
      weightedLambertTerm 1 1 q n -
        5 * weightedLambertTerm 1 1 (q ^ 5) n) :=
    hs1.sub (hs5.mul_left (5 : ℂ))
  apply hs.congr
  intro n
  simp [ch03LambertTerm, weightedLambertTerm, Nat.add_comm, pow_mul] <;> ring

private theorem entry326_rhs_eq (q : ℂ) :
    RNotes.PartI.Chapter03.Entry_3_2_6.rhs q =
      1 + 6 * (∑' n : ℕ, ch03LambertTerm q 5 n) := by
  norm_num [RNotes.PartI.Chapter03.Entry_3_2_6.rhs, ch03LambertTerm]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open RNotes.PartI.Chapter03 (F G H fm)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02.ProductDerivative
  (weightedLambertTerm weightedLambertTerm_summable)
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
  let v : ℂ := q * ch03RRF q ^ 5
  (Summable (ch03LambertTerm q 5)) ∧
  (ch03RRConverges q) ∧
  (v ≠ 0) ∧
  ((eulerF q) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
  ((q * (v + 1 / v) * (eulerF (q ^ 5) ^ 5 / eulerF q)) = (1 + 6 * ∑' n : ℕ, ch03LambertTerm q 5 n)) := by
  dsimp only
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hF : ch03RRF q ≠ 0 := by
    rw [entry326_RRF_eq q hq]
    exact F_ne_zero_disk q hq
  have hv : q * ch03RRF q ^ 5 ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero 5 hF)
  have hE : eulerF q ≠ 0 := by
    rw [entry326_euler_eq]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hm5 : Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k) :=
    (RNotes.qPochhammer_converges (q ^ 5) (q ^ 5) h5).multipliable
  have hm : Multipliable (fun k : ℕ => 1 - q * q ^ k) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  refine ⟨entry326_lambert_summable q hq, entry326_converges q hq,
    hv, hE, hm5, hm, ?_⟩
  rw [entry326_RRF_eq q hq, entry326_euler_eq (q ^ 5), entry326_euler_eq q]
  calc
    _ = q * (1 / (q * F q ^ 5) + q * F q ^ 5) * fm (q ^ 5) ^ 5 / fm q := by
      simp only [div_eq_mul_inv]
      ring
    _ = RNotes.PartI.Chapter03.Entry_3_2_6.rhs q :=
      RNotes.PartI.Chapter03.Entry_3_2_6.quintic_plus_lambert q hq hq0
    _ = _ := entry326_rhs_eq q
