-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:22:30.573543+00:00
-- url     : https://prove2.me/submissions/37500048-7829-4d0b-bd25-796e07439f1a

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_db.hex_d5.Def_RamanujanLostNotebook_PartI_ch03_ch03LambertTerm
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_fb.hex_07.Def_RNotes_PartI_Chapter03_Entry_3_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_5`

Title: Lambert series and the Rogers fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.5, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_5.entry_3_2_5` (approximant form: `q * (vApprox q n + 1 / vApprox q n) * fm (q^5)^5 / fm q → rhs q`, `vApprox q n = q * Fapprox (q^5) n`); the scalar form `Entry_3_2_5.productV_lambert` is public but stated with the private `productV`; statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node is the scalar identity at `v = q * ch03RRF (q ^ 5)`; rnote's public statement is a limit of approximants. Pass to the limit with `RNotes.PartI.Chapter03.RRConvergentBridge.Fapprox_tendsto_H_div_G` at `q ^ 5`, `v ≠ 0`, continuity of `x + 1/x`, and uniqueness of limits.
Difference: node right side `1 + 1 * ∑' n, ch03LambertTerm q 25 n` versus rnote `rhs q = 1 + ∑' n, (...)` with `(25 : ℂ)` where the platform has `((25 : ℕ) : ℂ)`; grouping `q * (v + 1/v) * (A / B)` versus `q * (v + 1/v) * A / B` (ring).
Difference: extra conjuncts: `Summable (ch03LambertTerm q 25)`, `ch03RRConverges (q ^ 5)`, `v ≠ 0`, `eulerF q ≠ 0`, two `Multipliable` facts.
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter03 (G H fm Fapprox)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto
    Fapprox_tendsto_H_div_G G_ne_zero_disk H_ne_zero_disk)
open RNotes.PartI.Chapter02.ProductDerivative
  (weightedLambertTerm weightedLambertTerm_summable)
open RNotes.PartI.Chapter03.Entry_3_2_5 (vApprox rhs)

/-- Align both registers of both continuants, after the exceptional
initial numerator register B_{-1}=0 has been consumed. -/
private theorem p325_state (z : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => z ^ k) (n + 1) =
      ((K z 0 (n + 1), K z 0 (n + 2)),
       (K z 1 n, K z 1 (n + 1))) := by
  induction n with
  | zero => simp [ch03Continuants, K_step]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K z 0 (n + 2), K z 0 (n + 2) + z ^ (n + 2) * K z 0 (n + 1)),
         (K z 1 (n + 1), K z 1 (n + 1) + z ^ (n + 2) * K z 1 n)) =
        ((K z 0 (n + 2), K z 0 (n + 3)),
         (K z 1 (n + 1), K z 1 (n + 2)))
      simp only [show n + 3 = (n + 1) + 2 by omega,
        K_step z 0 (n + 1), K_step z 1 n,
        Nat.zero_add, show 1 + n + 1 = n + 2 by omega]

private theorem p325_convergent_K (z : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => z ^ k) n =
      K z 1 n / K z 0 (n + 1) := by
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants]
  | succ n => rw [ch03Convergent, p325_state z n]

private theorem p325_convergent_limit (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => z ^ k)) atTop
      (𝓝 (H z / G z)) := by
  have he : ch03Convergent (fun k : ℕ => z ^ k) =
      (fun n : ℕ =>
        RNotesQseries.PartII.Ch07.rrPolyH z n /
          RNotesQseries.PartII.Ch07.rrPoly z (n + 1)) := by
    funext n
    rw [p325_convergent_K, K_eq_rrPolyH, K_eq_rrPoly]
  rw [he]
  exact schur_quotient_tendsto z hz

private theorem p325_value (z : ℂ) (hz : ‖z‖ < 1) :
    ch03RRF z = H z / G z := by
  classical
  have ht := p325_convergent_limit z hz
  have hex : ∃ w : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => z ^ k)) atTop (𝓝 w) :=
    ⟨H z / G z, ht⟩
  unfold ch03RRF ch03SequenceValue
  rw [dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) ht

private theorem p325_euler (z : ℂ) : eulerF z = fm z := rfl

private theorem p325_lambert_term (q : ℂ) (n : ℕ) :
    ch03LambertTerm q 25 n =
      weightedLambertTerm 1 1 q n -
        (25 : ℂ) * weightedLambertTerm 1 1 (q ^ 25) n := by
  simp only [ch03LambertTerm, weightedLambertTerm, one_mul,
    Nat.add_comm 1 n, pow_mul]
  norm_num <;> ring

private theorem p325_rhs (q : ℂ) :
    rhs q = (1 + 1 * ∑' n : ℕ, ch03LambertTerm q 25 n) := by
  simp [rhs, ch03LambertTerm]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter03 (G H fm Fapprox)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto
    Fapprox_tendsto_H_div_G G_ne_zero_disk H_ne_zero_disk)
open RNotes.PartI.Chapter02.ProductDerivative
  (weightedLambertTerm weightedLambertTerm_summable)
open RNotes.PartI.Chapter03.Entry_3_2_5 (vApprox rhs)
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
  let v : ℂ := q * ch03RRF (q ^ 5)
  (Summable (ch03LambertTerm q 25)) ∧
  (ch03RRConverges (q ^ 5)) ∧
  (v ≠ 0) ∧
  ((eulerF q) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
  ((q * (v + 1 / v) * (eulerF (q ^ 5) ^ 5 / eulerF q)) = (1 + 1 * ∑' n : ℕ, ch03LambertTerm q 25 n)) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h25 : ‖q ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs1 := weightedLambertTerm_summable 1 1 (by decide) (by decide) hq
  have hs25 := weightedLambertTerm_summable 1 1 (by decide) (by decide) h25
  have hsum : Summable (ch03LambertTerm q 25) :=
    (hs1.sub (hs25.mul_left (25 : ℂ))).congr
      (fun n => (p325_lambert_term q n).symm)
  have hv := p325_value (q ^ 5) h5
  have hconv : ch03RRConverges (q ^ 5) := by
    unfold ch03RRConverges
    rw [hv]
    exact p325_convergent_limit (q ^ 5) h5
  have hv0 : q * ch03RRF (q ^ 5) ≠ 0 := by
    rw [hv]
    exact mul_ne_zero hq0
      (div_ne_zero (H_ne_zero_disk (q ^ 5) h5)
        (G_ne_zero_disk (q ^ 5) h5))
  have hfm0 : fm q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hE0 : eulerF q ≠ 0 := by
    rw [p325_euler]
    exact hfm0
  have hm5 : Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k) :=
    (RNotes.qPochhammer_converges (q ^ 5) (q ^ 5) h5).multipliable
  have hm1 : Multipliable (fun k : ℕ => 1 - q * q ^ k) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  have htV : Tendsto (vApprox q) atTop
      (𝓝 (q * ch03RRF (q ^ 5))) := by
    rw [hv]
    exact (tendsto_const_nhds (x := q)).mul
      (Fapprox_tendsto_H_div_G (q ^ 5) h5)
  have htI : Tendsto (fun n : ℕ => (1 : ℂ) / vApprox q n) atTop
      (𝓝 (1 / (q * ch03RRF (q ^ 5)))) :=
    (tendsto_const_nhds (x := (1 : ℂ))).div htV hv0
  have ht : Tendsto (fun n : ℕ =>
      q * (vApprox q n + 1 / vApprox q n) * fm (q ^ 5) ^ 5 / fm q)
      atTop
      (𝓝 (q * (q * ch03RRF (q ^ 5) + 1 / (q * ch03RRF (q ^ 5))) *
        fm (q ^ 5) ^ 5 / fm q)) :=
    (((tendsto_const_nhds (x := q)).mul (htV.add htI)).mul
      (tendsto_const_nhds (x := fm (q ^ 5) ^ 5))).div
        (tendsto_const_nhds (x := fm q)) hfm0
  have hscalar :
      q * (q * ch03RRF (q ^ 5) + 1 / (q * ch03RRF (q ^ 5))) *
        fm (q ^ 5) ^ 5 / fm q = rhs q :=
    tendsto_nhds_unique ht
      (RNotes.PartI.Chapter03.Entry_3_2_5.entry_3_2_5 q hq hq0)
  refine ⟨hsum, hconv, hv0, hE0, hm5, hm1, ?_⟩
  calc
    _ = q * (q * ch03RRF (q ^ 5) + 1 / (q * ch03RRF (q ^ 5))) *
        fm (q ^ 5) ^ 5 / fm q := by
      simp only [p325_euler, mul_div_assoc]
    _ = rhs q := hscalar
    _ = _ := p325_rhs q
