-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:29:00.11982+00:00
-- url     : https://prove2.me/submissions/4ab29351-fd2b-475b-ae37-e0da19fb622d

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_90.hex_ee.Def_RNotes_PartI_Chapter12_Entry_12_3_8
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_8`

Title: Sixth-root identity between two mock theta series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.8, p. 271, eq. (12.3.18).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_8.entry_12_3_8 (q r) (hq : ‖q‖ < 1) (hr : r ^ 6 = q)`, display (12.3.18). Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: rnote needs only `r ^ 6 = q`; the node fixes the branch (`q = r = 0`, or `q = exp z`, `r = exp (z / 6)` with `z.re < 0`), which implies it.
Difference: the node's nonvanishing hypotheses `hd*` are extra (not needed by the rnote theorem).
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry_12_3_8_summable_div_of_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ → ℕ) (hk : ∀ n, n ≤ k n)
    (d : ℕ → ℂ) (L : ℂ) (hd : Tendsto d atTop (𝓝 L)) (hL : L ≠ 0) :
    Summable (fun n => q ^ (k n) / d n) := by
  have hi : Tendsto (fun n : ℕ => (d n)⁻¹) atTop (𝓝 L⁻¹) :=
    hd.inv₀ hL
  simp only [div_eq_mul_inv]
  exact RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto
    (q := q) hq (k := k) hk (f := fun n => (d n)⁻¹) (L := L⁻¹) hi

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem solution (q r : ℂ) (hq : ‖q‖ < 1)
    (hbranch : (q = 0 ∧ r = 0) ∨
      ∃ z : ℂ, z.re < 0 ∧ q = Complex.exp z ∧ r = Complex.exp (z / 6))
    (hd0 : ∀ n : ℕ, ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, (qPoch ((r ^ 3)) (q) ((n + 1))) ≠ 0)
    (hd2 : (qPochInf (q) (q)) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch (r) (q) ((n + 1))) * (qPoch ((r ^ 5)) (q) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ ((n ^ 2) + n)) / ((qPoch ((r ^ 3)) (q) ((n + 1))) ^ 2))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = (((1 / 2) + (((r ^ 2) / 2) * (∑' n : ℕ, s1 n))) + (((thetaPsi (r)) ^ 2) / (2 * (qPochInf (q) (q))))) := by
  clear hd2
  have hr6 : r ^ 6 = q := by
    rcases hbranch with ⟨hq0, hr0⟩ | ⟨z, _, hqz, hrz⟩
    · simp [hq0, hr0]
    · rw [hqz, hrz, ← Complex.exp_nat_mul]
      congr 1 <;> norm_num <;> ring
  have hp (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n :=
    (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have hPsi (a : ℂ) :
      thetaPsi a = RNotes.PartI.Chapter12.PF.ramPsi a := rfl
  have hInf (a b : ℂ) :
      qPochInf a b = RNotes.qPochhammerInfinity a b := rfl
  have hd0' (n : ℕ) :
      RNotes.Upstream.finiteQPoch r q (n + 1) *
        RNotes.Upstream.finiteQPoch (r ^ 5) q n ≠ 0 := by
    simpa only [hp] using hd0 n
  have hd1' (n : ℕ) :
      RNotes.Upstream.finiteQPoch (r ^ 3) q (n + 1) ≠ 0 := by
    simpa only [hp] using hd1 n
  have hA : RNotes.qPochhammerInfinity r q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch r q hq
    intro n
    cases n with
    | zero =>
      simpa only [RNotes.Upstream.finiteQPoch_zero] using (one_ne_zero : (1 : ℂ) ≠ 0)
    | succ n =>
      intro he
      exact hd0' n (by rw [he, zero_mul])
  have hB : RNotes.qPochhammerInfinity (r ^ 5) q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (r ^ 5) q hq
    intro n he
    exact hd0' n (by rw [he, mul_zero])
  have hC : RNotes.qPochhammerInfinity (r ^ 3) q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (r ^ 3) q hq
    intro n
    cases n with
    | zero =>
      simpa only [RNotes.Upstream.finiteQPoch_zero] using (one_ne_zero : (1 : ℂ) ≠ 0)
    | succ n => exact hd1' n
  have tA : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch r q (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity r q)) :=
    (RNotes.tendsto_finiteQPoch_atTop r q hq).comp (tendsto_add_atTop_nat 1)
  have tB : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (r ^ 5) q n)
      atTop (𝓝 (RNotes.qPochhammerInfinity (r ^ 5) q)) :=
    RNotes.tendsto_finiteQPoch_atTop (r ^ 5) q hq
  have tC : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (r ^ 3) q (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity (r ^ 3) q)) :=
    (RNotes.tendsto_finiteQPoch_atTop (r ^ 3) q hq).comp (tendsto_add_atTop_nat 1)
  have hk0 (n : ℕ) : n ≤ n ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [pow_two]
      calc
        n = n * 1 := by simp
        _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have hk1 (n : ℕ) : n ≤ n ^ 2 + n := by omega
  have tD : Tendsto
      (fun n : ℕ => (RNotes.Upstream.finiteQPoch (r ^ 3) q (n + 1)) ^ 2)
      atTop (𝓝 ((RNotes.qPochhammerInfinity (r ^ 3) q) ^ 2)) := by
    simpa only [pow_two] using (tC.mul tC)
  dsimp only
  simp only [hp, hPsi, hInf]
  refine ⟨?_, ?_, ?_⟩
  · exact entry_12_3_8_summable_div_of_tendsto q hq
      (fun n => n ^ 2) hk0
      (fun n => RNotes.Upstream.finiteQPoch r q (n + 1) *
        RNotes.Upstream.finiteQPoch (r ^ 5) q n)
      (RNotes.qPochhammerInfinity r q * RNotes.qPochhammerInfinity (r ^ 5) q)
      (tA.mul tB) (mul_ne_zero hA hB)
  · exact entry_12_3_8_summable_div_of_tendsto q hq
      (fun n => n ^ 2 + n) hk1
      (fun n => (RNotes.Upstream.finiteQPoch (r ^ 3) q (n + 1)) ^ 2)
      ((RNotes.qPochhammerInfinity (r ^ 3) q) ^ 2)
      tD (pow_ne_zero 2 hC)
  · exact RNotes.PartI.Chapter12.Entry_12_3_8.entry_12_3_8 q r hq hr6
