-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_5_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:03:02.447604+00:00
-- url     : https://prove2.me/submissions/a0089b54-3f01-4ffa-b359-353d8c40d7d5

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_6b.hex_71.Def_RNotes_PartI_Chapter12_Entry_12_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_5_1`

Title: Linear and quadratic exponents give the same q-series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.1, p. 280, eq. (12.5.1).
Follows from: `RNotes.PartI.Chapter12.Entry_12_5_1.entry_12_5_1 (q) : RNotes.PartI.Chapter12.entry_12_5_1 q`, display (12.5.1), statement def `RNotes.PartI.Chapter12.entry_12_5_1` (hypothesis `domain q`).
Difference: the node's nonvanishing hypotheses `hd*` are extra (not needed by the rnote theorem).
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: the rnote statement uses the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
-/
namespace RamanujanLostNotebook.PartI


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-(q ^ 2))) ((q ^ 2)) (n)) * (q ^ (n + 1))) / (qPoch (q) ((q ^ 2)) ((n + 1))))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = (∑' n : ℕ, s1 n) := by
  intro s0 s1
  have hpoch (a Q : ℂ) (n : ℕ) :
      RNotes.Upstream.finiteQPoch a Q n = qPoch a Q n :=
    RNotes.finiteQPoch_eq_prod_range a Q n
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hDne (n : ℕ) :
      RNotes.Upstream.finiteQPoch q (q ^ 2) n ≠ 0 := by
    cases n with
    | zero => simp [RNotes.Upstream.finiteQPoch_zero]
    | succ n => simpa only [hpoch, Nat.succ_eq_add_one] using hd0 n
  have hI : RNotes.qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch q (q ^ 2) hQ hDne
  have hD : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity q (q ^ 2))) := by
    exact (Filter.tendsto_add_atTop_iff_nat 1).2
      (RNotes.tendsto_finiteQPoch_atTop q (q ^ 2) hQ)
  have hD2 : Tendsto
      (fun n : ℕ => (RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)) ^ 2)
      atTop (𝓝 ((RNotes.qPochhammerInfinity q (q ^ 2)) ^ 2)) := by
    simpa only [pow_two] using hD.mul hD
  have hC0 : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n /
        RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 2) /
        RNotes.qPochhammerInfinity q (q ^ 2))) :=
    (RNotes.tendsto_finiteQPoch_atTop (-(q ^ 2)) (q ^ 2) hQ).div hD hI
  have hC1 : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n /
        (RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)) ^ 2)
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) (q ^ 2) /
        (RNotes.qPochhammerInfinity q (q ^ 2)) ^ 2)) :=
    (RNotes.tendsto_finiteQPoch_atTop (-q) (q ^ 2) hQ).div hD2 (pow_ne_zero 2 hI)
  have hs0 : Summable s0 := by
    have hs := RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto hq
      (k := fun n => n + 1) (fun n => Nat.le_succ n) hC0
    apply hs.congr
    intro n
    simp only [s0, hpoch, div_eq_mul_inv] <;> ring
  have hs1 : Summable s1 := by
    have hs := RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto hq
      (k := fun n => (n + 1) ^ 2) (fun n => by nlinarith) hC1
    apply hs.congr
    intro n
    simp only [s1, hpoch, div_eq_mul_inv] <;> ring
  refine ⟨hs0, hs1, ?_⟩
  have he := RNotes.PartI.Chapter12.Entry_12_5_1.entry_12_5_1 q
  unfold RNotes.PartI.Chapter12.entry_12_5_1 at he
  simpa only [s0, s1, hpoch] using (he hq)
