-- Prove2me | Definitions.hex_ad.hex_cf.Def_RNotes_PartI_Chapter12_Entry_12_3_3
-- name    : RNotes_PartI_Chapter12_Entry_12_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:25:45.700098+00:00
-- url     : https://prove2.me/theorems/adcf9341-20bc-5537-930a-4bd1f1fe4910
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 84 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_3 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_85.hex_50.Def_RNotes_PartI_Chapter12_Entry_12_3_4
import Definitions.hex_88.hex_16.Def_RNotes_Foundation_AbelAlternatingLimit
import Definitions.hex_66.hex_c0.Def_RNotes_Foundation_QPochhammerRate
import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_9f.hex_b0.Def_RNotes_PartII_Chapter06_Entry_6_4_6_AbelBridge
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.3 (lost notebook p. 4; First Version)

Printed page 266, one-based PDF page 269, display (12.3.5).

Verbatim:
```text
 ∑_{n=0}^{∞} (-1)^n (q;q^2)_n q^{n^2} / ((-aq^2;q^2)_n (-q^2/a;q^2)_n)
   = ∑_{n=0}^{∞} (-1)^n (q;q^2)_n / ((-aq;q)_n (-q/a;q)_n)
     + (q;q^2)_∞ φ(-q) / (2 (-aq;q)_∞ (-q/a;q)_∞).
```
The book states immediately: "This identity has an obvious problem; namely, the
first series on the right side of (12.3.5) is clearly a divergent series."
It then gives the Abel regularization (12.3.6),
```text
 lim_{α→1^-} ∑_{n=0}^{∞} (-1)^n (αq;q)_n (q;q^2)_n α^n / ((q;q)_n (-αaq;q)_n (-αq/a;q)_n)
   = (q;q^2)_∞ / (2 (q^2;q^2)_∞) ∑_{n=-∞}^{∞} (1+1/a)(1+a) q^{n(n+1)/2} / ((1+aq^n)(1+q^n/a)),
```
and restates the entry as Entry 12.3.4 (separate file).

This file records:
* `literalStatement`: the printed display verbatim, with Lean's totalized
  `tsum` (it has no mathematical content because of the divergence);
* `printed_first_series_not_summable` (PROVED): the book's divergence claim —
  the terms tend to `(-1)^n (q;q^2)_∞/((-aq;q)_∞(-q/a;q)_∞) ≠ 0`;
* `abel_regularization` (12.3.6), stated with `sorry`.

Hypotheses: `|q| < 1`, `q ≠ 0`, `a ≠ 0`, `-a ∉ {q^k : k ∈ ℤ}`.

Numerical check of (12.3.6) at `q = 0.31+0.17i`, `a = 0.7-0.4i`: the Abel sum at
`α = 0.99, 0.999, 0.9999` differs from the right side by `8.3e-4, 8.4e-5, 8.4e-6`
(linear convergence in `1-α` to the stated limit).  Verdict for (12.3.6): TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_3

open RNotes RNotes.PartI.Chapter12.PF
open Filter
open scoped Topology

/-- Domain for the entry. -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)

/-- The first series on the right side of (12.3.5), termwise. -/
noncomputable def printedTerm (q a : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch q (q ^ 2) n / (poch (-(a * q)) q n * poch (-(q / a)) q n)

/-- The printed display (12.3.5), verbatim (totalized `tsum`). -/
def literalStatement (q a : ℂ) : Prop :=
  (∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (n ^ 2) /
      (poch (-(a * q ^ 2)) (q ^ 2) n * poch (-(q ^ 2 / a)) (q ^ 2) n)) =
    (∑' n : ℕ, printedTerm q a n) +
      pinf q (q ^ 2) * ramPhi (-q) / (2 * pinf (-(a * q)) q * pinf (-(q / a)) q)

/-- The book's remark: the first series on the right of (12.3.5) diverges. -/
theorem printed_first_series_not_summable (q a : ℂ) (h : Domain q a) :
    ¬ Summable (printedTerm q a) := by
  obtain ⟨hq, hq0, ha0, horb⟩ := h
  intro hs
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  -- nonvanishing of the three limiting products
  have hpow_lt : ∀ m : ℕ, 0 < m → ‖q ^ m‖ < 1 := fun m hm => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hnum : pinf q (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero q (q ^ 2) hq2
    intro n
    rw [qPochhammerFactor]
    intro h0
    have h1 : q ^ (2 * n + 1) = 1 := by
      rw [show q ^ (2 * n + 1) = q * (q ^ 2) ^ n by ring]
      exact (sub_eq_zero.mp h0).symm
    have := hpow_lt (2 * n + 1) (by omega)
    rw [h1] at this
    simp at this
  have hden1 : pinf (-(a * q)) q ≠ 0 := by
    apply qPochhammerInfinity_ne_zero _ q hq
    intro n
    rw [qPochhammerFactor]
    intro h0
    apply horb (-((n : ℤ) + 1))
    have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp
    linear_combination h0
  have hden2 : pinf (-(q / a)) q ≠ 0 := by
    apply qPochhammerInfinity_ne_zero _ q hq
    intro n
    rw [qPochhammerFactor]
    intro h0
    apply horb ((n : ℤ) + 1)
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp at h0
    linear_combination h0
  set L : ℂ := pinf q (q ^ 2) / (pinf (-(a * q)) q * pinf (-(q / a)) q)
  have hL : L ≠ 0 := div_ne_zero hnum (mul_ne_zero hden1 hden2)
  have hg : Filter.Tendsto
      (fun n : ℕ => poch q (q ^ 2) n / (poch (-(a * q)) q n * poch (-(q / a)) q n))
      atTop (𝓝 L) :=
    (tendsto_finiteQPoch_atTop q (q ^ 2) hq2).div
      ((tendsto_finiteQPoch_atTop _ q hq).mul (tendsto_finiteQPoch_atTop _ q hq))
      (mul_ne_zero hden1 hden2)
  have hgn : Filter.Tendsto (fun n : ℕ => ‖printedTerm q a n‖) atTop (𝓝 ‖L‖) := by
    have := hg.norm
    refine this.congr (fun n => ?_)
    simp [printedTerm, mul_div_assoc]
  have hz : Filter.Tendsto (fun n : ℕ => ‖printedTerm q a n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  exact hL (norm_eq_zero.mp (tendsto_nhds_unique hgn hz))

open Topology
open scoped BigOperators
open RNotes.Foundation.BaileyUnitPair
open RNotes.Foundation.FiniteBaileyTransform
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open RNotes.PartII.Chapter06.ClearedSeed637

set_option maxHeartbeats 4000000

-- Helpers from the independent proof of Entry 12.3.4, including the
-- removable unit-pair endpoint. No use of that entry's conclusion.

private theorem diskpow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  have he : x = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hx
  exact (lt_irrefl 1) hx

private theorem mul_disk (x Q : ℂ) (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖x * Q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg x)
    (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hx

private theorem plusA (q a : ℂ) (h : Domain q a) (j : ℤ) :
    1 + a * q ^ j ≠ 0 := by
  intro hz
  apply h.2.2.2 (-j)
  have hm : a * q ^ j = -1 := by linear_combination hz
  rw [zpow_neg]
  apply mul_right_cancel₀ (zpow_ne_zero j h.2.1)
  rw [hm, neg_mul, inv_mul_cancel₀ (zpow_ne_zero j h.2.1)]

private theorem plusB (q a : ℂ) (h : Domain q a) (j : ℤ) :
    1 + q ^ j / a ≠ 0 := by
  intro hz
  apply h.2.2.2 j
  have hm : q ^ j / a = -1 := by linear_combination hz
  have hm' := (div_eq_iff h.2.2.1).mp hm
  linear_combination hm'

private theorem regInfA (q a : ℂ) (h : Domain q a) :
    pinf (-(a*q)) q ≠ 0 := by
  apply pinf_ne_zero_of _ _ h.1
  intro n
  have hn := plusA q a h ((n+1 : ℕ) : ℤ)
  rw [zpow_natCast, pow_succ'] at hn
  simpa only [mul_assoc] using hn

private theorem regInfB (q a : ℂ) (h : Domain q a) :
    pinf (-(q/a)) q ≠ 0 := by
  apply pinf_ne_zero_of _ _ h.1
  intro n
  have hn := plusB q a h ((n+1 : ℕ) : ℤ)
  rw [zpow_natCast, pow_succ'] at hn
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hn

private theorem shiftRatio (b Q : ℂ) (k : ℕ)
    (h1 : 1-b*Q^k ≠ 0) (h2 : poch (b*Q) Q k ≠ 0) :
    poch b Q k / poch (b*Q) Q k = (1-b)/(1-b*Q^k) := by
  apply (div_eq_div_iff h2 h1).2
  simpa only [mul_comm] using (finiteQPoch_parameter_shift b Q k).symm

private noncomputable def unitExt (A Q : ℂ) (k : ℕ) : ℂ :=
  vwpContinuation A Q k * (-1 : ℂ)^k * Q^Nat.choose k 2 / poch Q Q k

private theorem unitExt_eq (A Q : ℂ) (hA : 1-A ≠ 0) (k : ℕ) :
    unitExt A Q k = classicalUnitAlpha A Q k := by
  unfold unitExt classicalUnitAlpha
  rw [vwpContinuation_eq_standard A Q hA]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem beta_expansion (A Q : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    Upstream.Bailey.Beta A Q f n =
      ∑ k ∈ Finset.range (n+1), f k / (poch Q Q (n-k)*poch (A*Q) Q (n+k)) := by
  rw [Upstream.Bailey.beta_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold Upstream.Bailey.Term RNotesQseries.PartII.Ch09.BaileyTerm
  have hQk : RNotesQseries.qPochhammer Q (n-k) = poch Q Q (n-k) :=
    (RNotesQseries.qPoch_q_eq_qPochhammer Q (n-k)).symm
  rw [hQk]

private theorem extPair_regular (A Q : ℂ) (N : ℕ) (hr : UnitPairRegular A Q N) :
    Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta N := by
  have he : unitExt A Q = classicalUnitAlpha A Q := funext (unitExt_eq A Q hr.1)
  rw [he]
  exact classicalUnitPair_upTo A Q N hr

private theorem extPair_disk (A Q : ℂ) (hA : ‖A‖ < 1) (hQ : ‖Q‖ < 1)
    (N : ℕ) : Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta N := by
  apply extPair_regular
  refine ⟨one_sub_ne A hA, ?_, ?_, ?_, ?_⟩
  · intro m hm _
    exact one_sub_ne _ (diskpow Q hQ m (by omega))
  · intro m _
    exact one_sub_ne _ (mul_disk A Q hA hQ m)
  · intro m _
    exact finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ m
  · intro m _
    have hh : ‖A*Q‖ < 1 := by simpa only [pow_one] using mul_disk A Q hA hQ 1
    exact finiteQPoch_ne_zero_of_norm_lt_one _ Q hh hQ m

-- Removable unit-pair endpoint; only a finite sum is passed to the limit.
private theorem extPair_one (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (N : ℕ) :
    Upstream.Bailey.IsPairUpTo 1 Q (unitExt 1 Q) classicalUnitBeta N := by
  let u : ℕ → ℂ := fun m => 1 + Q^(m+1)
  have hp : Tendsto (fun m : ℕ => Q^(m+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const Q
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [u, add_zero] using tendsto_const_nhds.add hp
  have huQ : Tendsto (fun m => u m * Q) atTop (𝓝 Q) := by
    simpa only [one_mul] using hu.mul_const Q
  have hF : ∀ᶠ m in atTop, poch (u m*Q) Q (2*N+1) ≠ 0 :=
    eventually_finiteQPoch_ne_zero_of_tendsto huQ
      (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (2*N+1))
  have hr : ∀ᶠ m in atTop, UnitPairRegular (u m) Q N := by
    filter_upwards [hF] with m hm
    have hnot : 1-u m ≠ 0 := by
      simpa [u] using neg_ne_zero.mpr (pow_ne_zero (m+1) hQ0)
    refine ⟨hnot, ?_, ?_, ?_, ?_⟩
    · intro j hj _
      exact one_sub_ne _ (diskpow Q hQ j (by omega))
    · intro j hj
      cases j with
      | zero => simpa using hnot
      | succ j =>
        have hh := finiteQPoch_factor_ne_zero_of_lt (u m*Q) Q
          (j := j) (M := 2*N+1) (by omega) hm
        simpa only [pow_succ', mul_assoc] using hh
    · intro j _
      exact finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ j
    · intro j hj
      exact finiteQPoch_prefix_ne_zero_of_le _ _ (by omega) hm
  intro n hn
  let S : ℂ → ℂ := fun A => ∑ k ∈ Finset.range (n+1),
    unitExt A Q k / (poch Q Q (n-k)*poch (A*Q) Q (n+k))
  have hc : ContinuousAt S 1 := by
    unfold S
    apply tendsto_finset_sum
    intro k hk
    have hv := (continuous_vwpContinuation Q k).continuousAt (x := (1 : ℂ))
    have hnum : ContinuousAt (fun A => unitExt A Q k) 1 := by
      unfold unitExt
      exact ((hv.mul continuousAt_const).mul continuousAt_const).div_const _
    have hd : ContinuousAt
        (fun A : ℂ => Upstream.finiteQPoch (A*Q) Q (n+k)) (1 : ℂ) := by
      exact ((RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter
        Q (n+k)).comp
        (continuous_id.mul continuous_const : Continuous (fun A : ℂ => A*Q))).continuousAt
    exact hnum.div (continuousAt_const.mul hd) (by
      simpa only [one_mul] using mul_ne_zero
        (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (n-k))
        (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (n+k)))
  have hl : Tendsto (fun m => S (u m)) atTop (𝓝 (S 1)) := hc.tendsto.comp hu
  have he : ∀ᶠ m in atTop, S (u m) = classicalUnitBeta n := by
    filter_upwards [hr] with m hm
    have hh := extPair_regular (u m) Q N hm n hn
    change classicalUnitBeta n = Upstream.Bailey.Beta (u m) Q (unitExt (u m) Q) n at hh
    rw [beta_expansion] at hh
    exact hh.symm
  have hlim := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  -- The preceding limit has the same value as the delta sequence.
  change classicalUnitBeta n = Upstream.Bailey.Beta 1 Q (unitExt 1 Q) n
  rw [beta_expansion]
  exact hlim.symm

private noncomputable def ratio (b c Q : ℂ) (k : ℕ) : ℂ :=
  (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))

private noncomputable def alpha (A b c Q : ℂ) (k : ℕ) : ℂ :=
  ratio b c Q k * Q^k * unitExt A Q k

private theorem seedPair (A b c Q : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hA0 : A ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b*c=A)
    (hAQ : ‖A*Q‖ < 1)
    (hbF : ∀ n, poch b Q n ≠ 0) (hcF : ∀ n, poch c Q n ≠ 0)
    (hbQ : ∀ n, poch (b*Q) Q n ≠ 0) (hcQ : ∀ n, poch (c*Q) Q n ≠ 0)
    (n : ℕ) (hu : Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta n) :
    (∑ k ∈ Finset.range (n+1),
      alpha A b c Q k / (poch Q Q (n-k)*poch (A*Q) Q (n+k))) =
      1/(poch (b*Q) Q n*poch (c*Q) Q n) := by
  have hbal : A*Q/(b*c)=Q := by rw [hbc]; field_simp
  have hbpar : A*Q/b=c*Q := by rw [← hbc]; field_simp
  have hcpar : A*Q/c=b*Q := by rw [← hbc]; field_simp
  have hE := fun m => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ m
  have hr := transformRegular_of_endpoints A Q b c n hA0 hQ0 hb hc (hE n)
    (finiteQPoch_ne_zero_of_norm_lt_one _ Q hAQ hQ (2*n+1))
    (hbF n) (hcF n) (by rw [hbpar]; exact hcQ n)
    (by rw [hcpar]; exact hbQ n) (by rw [hbal]; exact hE (n+1))
  have hpair := transformPairUpTo A Q b c (unitExt A Q) classicalUnitBeta n hu hr n le_rfl
  change Upstream.Bailey.TransformBeta A Q b c classicalUnitBeta n =
    Upstream.Bailey.Beta A Q (Upstream.Bailey.TransformAlpha A Q b c (unitExt A Q)) n at hpair
  rw [transformBeta_unit_eq_watsonSeedBeta, beta_expansion] at hpair
  have hAlpha (k : ℕ) :
      Upstream.Bailey.TransformAlpha A Q b c (unitExt A Q) k = alpha A b c Q k := by
    have hbn := finiteQPoch_factor_ne_zero_of_lt b Q (j := k) (M := k+1)
      (by omega) (hbF (k+1))
    have hcn := finiteQPoch_factor_ne_zero_of_lt c Q (j := k) (M := k+1)
      (by omega) (hcF (k+1))
    unfold Upstream.Bailey.TransformAlpha RNotesQseries.PartII.Ch09.BaileyTransformAlpha
    rw [hbal, hbpar, hcpar]
    unfold alpha ratio
    change poch b Q k * poch c Q k * Q^k /
      (poch (c*Q) Q k * poch (b*Q) Q k) * unitExt A Q k = _
    have h1 := shiftRatio b Q k hbn (hbQ k)
    have h2 := shiftRatio c Q k hcn (hcQ k)
    calc
      _ = (poch b Q k / poch (b*Q) Q k) *
          (poch c Q k / poch (c*Q) Q k) * Q^k * unitExt A Q k := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by
        rw [h1,h2]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  simp_rw [hAlpha] at hpair
  rw [← hpair, watsonSeedBeta, hbal, hbpar, hcpar]
  have hQn : Upstream.finiteQPochhammer Q n = poch Q Q n :=
    (RNotesQseries.qPoch_q_eq_qPochhammer Q n).symm
  rw [hQn]
  change poch Q Q n / (poch (c*Q) Q n*poch (b*Q) Q n*poch Q Q n) = _
  have hU : poch Q Q n ≠ 0 := hE n
  have hV := hbQ n
  have hW := hcQ n
  generalize poch Q Q n = U at hU ⊢
  generalize poch (b*Q) Q n = V at hV ⊢
  generalize poch (c*Q) Q n = W at hW ⊢
  field_simp [hU,hV,hW] <;> ring

private theorem ratioLimit (b c Q : ℂ) (hQ : ‖Q‖ < 1) :
    Tendsto (ratio b c Q) atTop (𝓝 ((1-b)*(1-c))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hb : Tendsto (fun k : ℕ => 1-b*Q^k) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (ht.const_mul b)
  have hc : Tendsto (fun k : ℕ => 1-c*Q^k) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (ht.const_mul c)
  first | exact (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1))))
        | (have hsimpa_aux := (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))); simp only [ratio, mul_one, div_one] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))); simp only [ratio, mul_one, div_one] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta ratio; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | (delta mul_one; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | (delta div_one; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1))))

private noncomputable def H (a : ℂ) : ℂ := (1+1/a)*(1+a)
private noncomputable def R (a x : ℂ) : ℂ := H a/((1+a*x)*(1+x/a))
private noncomputable def pos (q a : ℂ) (n : ℕ) : ℂ :=
  q^RNotesQseries.triangular n * R a (q^n)
private noncomputable def paired (q a : ℂ) (n : ℕ) : ℂ := (1+q^n)*pos q a n
private noncomputable def bilat (q a : ℂ) (n : ℤ) : ℂ :=
  H a*q^(n*(n+1)/2)/((1+a*q^n)*(1+q^n/a))

private theorem extEven (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    unitExt 1 Q (k+1) = (1+Q^(k+1))*((-1:ℂ)^(k+1)*Q^Nat.choose (k+1) 2) := by
  have hp := finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ k
  have hf := one_sub_ne _ (diskpow Q hQ (k+1) (by omega))
  unfold unitExt
  simp only [vwpContinuation,one_mul,poch]
  rw [Upstream.finiteQPoch_succ Q Q k, ← pow_succ' Q k]
  have he : Q^(2*(k+1))=(Q^(k+1))^2 := by rw [← pow_mul]; congr 1 <;> omega
  rw [he]
  generalize Upstream.finiteQPoch Q Q k = P at hp ⊢
  generalize Q^(k+1) = Z at hf ⊢
  field_simp [hp,hf] <;> ring

private theorem posLimit (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => R a (q^n)) atTop (𝓝 (H a)) := by
  have h := ratioLimit (-a) (-(1/a)) q hq
  have he (n : ℕ) : ratio (-a) (-(1/a)) q n=R a (q^n) := by
    unfold ratio R H
    simp only [sub_neg_eq_add,neg_mul]
    ring
  have he' : ratio (-a) (-(1/a)) q = (fun n : ℕ => R a (q^n)) := funext he
  rw [he'] at h
  simpa only [H, sub_neg_eq_add,mul_comm] using h

private theorem posSummable (q a : ℂ) (hq : ‖q‖ < 1) : Summable (pos q a) :=
  summable_pow_mul_of_tendsto hq (fun n => by
    change n ≤ n*(n+1)/2
    rw [RNotes.forward_triangular_eq_choose_add]
    omega) (posLimit q a hq)

private theorem negSummable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^n*pos q a n) := by
  apply (posSummable q a hq).norm.of_norm_bounded
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)

private theorem pairedSummable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (paired q a) := by
  apply ((posSummable q a hq).add (negSummable q a hq)).congr
  intro n
  unfold paired
  ring

private theorem posZero (q a : ℂ) (h : Domain q a) : pos q a 0=1 := by
  have ha := plusA q a h 0
  have hb := plusB q a h 0
  simp only [zpow_zero,mul_one] at ha hb
  unfold pos R H
  norm_num [RNotesQseries.triangular] <;> field_simp [ha,hb] <;> ring

private theorem bilat_pos (q a : ℂ) (n : ℕ) : bilat q a (n:ℤ)=pos q a n := by
  unfold bilat pos R
  change H a*q^thetaForwardInteger (n:ℤ)/((1+a*q^(n:ℤ))*(1+q^(n:ℤ)/a)) = _
  rw [← thetaForwardExponent_cast,zpow_natCast,thetaForwardExponent_natCast,zpow_natCast]
  change _ = q^(n*(n+1)/2)*(H a/((1+a*q^n)*(1+q^n/a)))
  ring

private theorem bilat_neg (q a : ℂ) (h : Domain q a) (n : ℕ) :
    bilat q a (-(n:ℤ))=q^n*pos q a n := by
  have hx : q^n ≠ 0 := pow_ne_zero _ h.2.1
  have ha := h.2.2.1
  have hd : (1+a*(q^n)⁻¹)*(1+(q^n)⁻¹/a) =
    ((1+a*q^n)*(1+q^n/a))/(q^n)^2 := by field_simp [hx,ha] <;> ring
  have hp : q^(n*(n-1)/2)*(q^n)^2=q^n*q^RNotesQseries.triangular n := by
    rw [← pow_mul,← pow_add,← pow_add]
    congr 1
    change n*(n-1)/2+n*2=n+n*(n+1)/2
    rw [RNotes.forward_triangular_eq_choose_add, Nat.choose_two_right]
    omega
  unfold bilat pos R
  change H a*q^thetaForwardInteger (-(n:ℤ))/((1+a*q^(-(n:ℤ)))*(1+q^(-(n:ℤ))/a)) = _
  rw [← thetaForwardExponent_cast,zpow_natCast,thetaForwardExponent_neg_natCast,
    zpow_neg,zpow_natCast,hd,div_div_eq_mul_div]
  calc
    _ = H a*(q^(n*(n-1)/2)*(q^n)^2)/((1+a*q^n)*(1+q^n/a)) := by ring
    _ = _ := by rw [hp]; ring

private theorem regAq (q a : ℂ) (h : Domain q a) (i n : ℕ) :
    poch (-(a*q^i)) q n ≠ 0 := by
  apply poch_ne_zero_of
  intro k
  have hn := plusA q a h ((i+k : ℕ) : ℤ)
  rw [zpow_natCast, pow_add] at hn
  simpa only [mul_assoc] using hn

private theorem regBq (q a : ℂ) (h : Domain q a) (i n : ℕ) :
    poch (-(q^i/a)) q n ≠ 0 := by
  apply poch_ne_zero_of
  intro k
  have hn := plusB q a h ((i+k : ℕ) : ℤ)
  rw [zpow_natCast, pow_add] at hn
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hn

-- A uniform geometric error package in a genuine neighborhood of the
-- parameter 1. The neighborhood need not be restricted to the Abel path.
private structure Approx (q : ℂ) (f : ℝ → ℕ → ℂ) (g : ℝ → ℂ) : Prop where
  finite_cont : ∀ n, ContinuousAt (fun t => f t n) 1
  limit_cont : ContinuousAt g 1
  estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 1, ∀ n : ℕ,
    ‖f t n‖ ≤ C ∧ ‖g t‖ ≤ C ∧ ‖f t n-g t‖ ≤ C*‖q‖^n

private theorem prefix_approx (q Q : ℂ) (hQ : ‖Q‖ < 1) (hle : ‖Q‖ ≤ ‖q‖)
    (x : ℝ → ℂ) (hx : ContinuousAt x 1) :
    Approx q (fun t n => poch (x t) Q n) (fun t => pinf (x t) Q) := by
  let M : ℝ := ‖x 1‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, ‖x t‖ ≤ M := by
    apply ((tendsto_norm.comp hx.tendsto).eventually
      (eventually_lt_nhds (show ‖x 1‖ < M by dsimp [M]; linarith))).mono
    intro t ht
    exact ht.le
  obtain ⟨K,hK,hKb⟩ := finite_and_infinite_pochhammer_uniform_bound637 Q hQ M hM
  let D : ℝ := M*K/(1-‖Q‖)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hM hK) (sub_nonneg.mpr hQ.le)
  refine ⟨?_, ?_, K+D, add_nonneg hK hD, ?_⟩
  · intro n
    have hc : Continuous (fun z : ℂ => poch z Q n) :=
      RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter Q n
    exact hc.continuousAt.comp hx
  · have hc : Continuous (fun z : ℂ => pinf z Q) :=
      (poch_differentiable637 Q hQ).continuous
    exact hc.continuousAt.comp hx
  · filter_upwards [hnear] with t ht n
    obtain ⟨hf,hg⟩ := hKb (x t) ht
    refine ⟨(hf n).trans (by linarith), hg.trans (by linarith), ?_⟩
    calc
      ‖poch (x t) Q n-pinf (x t) Q‖ ≤
          (‖x t‖*K/(1-‖Q‖))*‖Q‖^n :=
        finiteQPoch_error_bound_of_bounded (x t) Q K hQ hf n
      _ ≤ D*‖q‖^n := by
        have hh : ‖x t‖*K/(1-‖Q‖) ≤ D := by
          dsimp [D]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht hK) (sub_nonneg.mpr hQ.le)
        exact mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg Q) hle n)
          (pow_nonneg (norm_nonneg Q) n) hD
      _ ≤ (K+D)*‖q‖^n :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg q) n)

private theorem approx_mul {q : ℂ} {f F : ℝ → ℕ → ℂ} {g G : ℝ → ℂ}
    (hf : Approx q f g) (hF : Approx q F G) :
    Approx q (fun t n => f t n*F t n) (fun t => g t*G t) := by
  obtain ⟨C,hC,hCb⟩ := hf.estimate
  obtain ⟨D,hD,hDb⟩ := hF.estimate
  have hCD := mul_nonneg hC hD
  refine ⟨fun n => (hf.finite_cont n).mul (hF.finite_cont n),
    hf.limit_cont.mul hF.limit_cont, C*D+C*D, add_nonneg hCD hCD, ?_⟩
  filter_upwards [hCb,hDb] with t ht hT n
  obtain ⟨hf1,hg1,he1⟩ := ht n
  obtain ⟨hf2,hg2,he2⟩ := hT n
  have hbig : C*D ≤ C*D+C*D := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf1 hf2 (norm_nonneg _) hC).trans hbig
  · rw [norm_mul]
    exact (mul_le_mul hg1 hg2 (norm_nonneg _) hC).trans hbig
  · calc
      ‖f t n*F t n-g t*G t‖ =
          ‖(f t n-g t)*F t n+g t*(F t n-G t)‖ := by congr 1; ring
      _ ≤ ‖(f t n-g t)*F t n‖+‖g t*(F t n-G t)‖ := norm_add_le _ _
      _ ≤ (C*‖q‖^n)*D+C*(D*‖q‖^n) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul he1 hf2 (norm_nonneg _) (by positivity))
          (mul_le_mul hg1 he2 (norm_nonneg _) hC)
      _ = _ := by ring

private theorem prefix_inv_approx (q Q : ℂ) (hQ : ‖Q‖ < 1) (hle : ‖Q‖ ≤ ‖q‖)
    (x : ℝ → ℂ) (hx : ContinuousAt x 1) (h0 : pinf (x 1) Q ≠ 0) :
    Approx q (fun t n => (poch (x t) Q n)⁻¹) (fun t => (pinf (x t) Q)⁻¹) := by
  have hp := prefix_approx q Q hQ hle x hx
  obtain ⟨C,hC,hCb⟩ := hp.estimate
  have hg := hp.limit_cont.inv₀ h0
  have hf (n : ℕ) : poch (x 1) Q n ≠ 0 := by
    have hh : pinf (x 1) Q = poch (x 1) Q n * pinf (x 1 * Q^n) Q :=
      qPochhammerInfinity_eq_finite_mul_shift (x 1) Q hQ n
    intro hn
    exact h0 (hh.trans (by rw [hn, zero_mul]))
  let M : ℝ := ‖x 1‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, ‖x t‖ ≤ M := by
    apply ((tendsto_norm.comp hx.tendsto).eventually
      (eventually_lt_nhds (show ‖x 1‖ < M by dsimp [M]; linarith))).mono
    intro t ht
    exact ht.le
  obtain ⟨K,hK,hKb⟩ := finite_and_infinite_pochhammer_uniform_bound637 Q hQ M hM
  let I : ℝ := ‖(pinf (x 1) Q)⁻¹‖+1
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hinv : ∀ᶠ t : ℝ in 𝓝 1, ‖(pinf (x t) Q)⁻¹‖ ≤ I := by
    apply ((tendsto_norm.comp hg.tendsto).eventually
      (eventually_lt_nhds (show ‖(pinf (x 1) Q)⁻¹‖ < I by dsimp [I]; linarith))).mono
    intro t ht
    exact ht.le
  have hnon : ∀ᶠ t : ℝ in 𝓝 1, pinf (x t) Q ≠ 0 :=
    hp.limit_cont.tendsto.eventually_ne h0
  let D : ℝ := K*I+I
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E : ℝ := D+C*D*D
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨fun n => (hp.finite_cont n).inv₀ (hf n), hg, E, hE, ?_⟩
  filter_upwards [hnear,hinv,hnon,hCb] with t ht hi hz hb n
  have htail : ‖x t*Q^n‖ ≤ M := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans ht
  have htailb := (hKb (x t*Q^n) htail).2
  have hsplit : pinf (x t) Q = poch (x t) Q n * pinf (x t*Q^n) Q :=
    qPochhammerInfinity_eq_finite_mul_shift (x t) Q hQ n
  have hf0 : poch (x t) Q n ≠ 0 := by
    intro he
    exact hz (hsplit.trans (by rw [he, zero_mul]))
  have hid : (poch (x t) Q n)⁻¹ =
      pinf (x t*Q^n) Q*(pinf (x t) Q)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hz).2
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
  have hb1 : ‖(poch (x t) Q n)⁻¹‖ ≤ D := by
    rw [hid,norm_mul]
    exact (mul_le_mul htailb hi (norm_nonneg _) hK).trans
      (by dsimp [D]; linarith)
  have hb2 : ‖(pinf (x t) Q)⁻¹‖ ≤ D :=
    hi.trans (by dsimp [D]; nlinarith only [mul_nonneg hK hI])
  have hDE : D ≤ E := by
    dsimp [E]
    nlinarith only [mul_nonneg (mul_nonneg hC hD) hD]
  refine ⟨hb1.trans hDE,hb2.trans hDE,?_⟩
  have herr : (poch (x t) Q n)⁻¹-(pinf (x t) Q)⁻¹ =
      (pinf (x t) Q-poch (x t) Q n)*(poch (x t) Q n)⁻¹*(pinf (x t) Q)⁻¹ := by
    field_simp [hf0,hz] <;> ring
  rw [herr,norm_mul,norm_mul,norm_sub_rev]
  calc
    _ ≤ (C*‖q‖^n)*D*D :=
      mul_le_mul (mul_le_mul (hb n).2.2 hb1 (norm_nonneg _) (by positivity))
        hb2 (norm_nonneg _) (by positivity)
    _ = (C*D*D)*‖q‖^n := by ring
    _ ≤ E*‖q‖^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg q) n)
      dsimp [E]
      linarith

private theorem approx_error_summable {q : ℂ} (hq : ‖q‖ < 1)
    {f : ℕ → ℂ} {g : ℂ} {C : ℝ}
    (he : ∀ n, ‖f n-g‖ ≤ C*‖q‖^n) :
    Summable (fun n => f n-g) :=
  ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_norm_bounded he

private theorem approx_abel {q : ℂ} (hq : ‖q‖ < 1)
    {f : ℝ → ℕ → ℂ} {g : ℝ → ℂ} (hp : Approx q f g) :
    Tendsto (fun t : ℝ => ∑' n : ℕ, (-(t:ℂ))^n*f t n)
      (𝓝[Set.Iio 1] 1) (𝓝 (g 1/2 + ∑' n : ℕ, (-1:ℂ)^n*(f 1 n-g 1))) := by
  obtain ⟨C,hC,hCb⟩ := hp.estimate
  have hb := hCb.filter_mono (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[Set.Iio 1] 1) (𝓝 (1:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg := hp.limit_cont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hunit : ∀ᶠ t : ℝ in 𝓝[Set.Iio 1] 1, 0 ≤ t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht ht0
    exact ⟨ht0.le,ht⟩
  have herr : Tendsto (fun t : ℝ => ∑' n : ℕ, (-(t:ℂ))^n*(f t n-g t))
      (𝓝[Set.Iio 1] 1) (𝓝 (∑' n : ℕ, (-1:ℂ)^n*(f 1 n-g 1))) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    · intro n
      exact (hcast.neg.pow n).mul
        (((hp.finite_cont n).tendsto.mono_left nhdsWithin_le_nhds).sub hg)
    · filter_upwards [hb,hunit] with t ht hu n
      exact (norm_alternating_real_power_mul_le t hu.1 hu.2.le _ n).trans (ht n).2.2
  have hconst : Tendsto (fun t : ℝ => g t/(1+(t:ℂ))) (𝓝[Set.Iio 1] 1)
      (𝓝 (g 1/2)) := by
    first | exact hg.div (tendsto_const_nhds.add hcast) (by norm_num : (1:ℂ)+1 ≠ 0)
          | (have hsimpa_aux := hg.div (tendsto_const_nhds.add hcast) (by norm_num : (1:ℂ)+1 ≠ 0); simp only [one_add_one_eq_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hg.div (tendsto_const_nhds.add hcast) (by norm_num : (1:ℂ)+1 ≠ 0); simp only [one_add_one_eq_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta one_add_one_eq_two; simpa only [one_add_one_eq_two] using hg.div (tendsto_const_nhds.add hcast) (by norm_num : (1:ℂ)+1 ≠ 0))
          | simpa only [one_add_one_eq_two] using hg.div (tendsto_const_nhds.add hcast) (by norm_num : (1:ℂ)+1 ≠ 0)
  apply (hconst.add herr).congr'
  filter_upwards [hb,hunit] with t ht hu
  exact (alternating_abel_decomposition (f t) (g t)
    (approx_error_summable hq (fun n => (ht n).2.2)) t hu.1 hu.2).symm

private noncomputable def coeff (q a : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  poch ((t:ℂ)*q) q n * poch q (q^2) n * (poch q q n)⁻¹ *
    (poch (-((t:ℂ)*a*q)) q n)⁻¹ * (poch (-((t:ℂ)*q/a)) q n)⁻¹

private noncomputable def coeffLimit (q a : ℂ) (t : ℝ) : ℂ :=
  pinf ((t:ℂ)*q) q * pinf q (q^2) * (pinf q q)⁻¹ *
    (pinf (-((t:ℂ)*a*q)) q)⁻¹ * (pinf (-((t:ℂ)*q/a)) q)⁻¹

private noncomputable def fixedCoeff (q a : ℂ) (n : ℕ) : ℂ :=
  poch q (q^2) n / (poch (-(a*q)) q n * poch (-(q/a)) q n)

private theorem coeff_one (q a : ℂ) (h : Domain q a) (n : ℕ) :
    coeff q a 1 n = fixedCoeff q a n := by
  simp only [coeff,fixedCoeff,Complex.ofReal_one,one_mul,div_eq_mul_inv,mul_inv_rev]
  have hn := finiteQPoch_ne_zero_of_norm_lt_one q q h.1 h.1 n
  calc
    _ = (poch q q n*(poch q q n)⁻¹)*poch q (q^2) n*
        (poch (-(a*q)) q n)⁻¹*(poch (-(q/a)) q n)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]; ring

private theorem coeff_approx (q a : ℂ) (h : Domain q a) :
    Approx q (coeff q a) (coeffLimit q a) := by
  have hq2 := diskpow q h.1 2 (by decide)
  have hle : ‖q^2‖ ≤ ‖q‖ := by
    rw [norm_pow,pow_two]
    exact mul_le_of_le_one_right (norm_nonneg q) h.1.le
  have h1 := prefix_approx q q h.1 le_rfl
    (fun t : ℝ => (t:ℂ)*q) (by fun_prop)
  have h2 := prefix_approx q (q^2) hq2 hle
    (fun _ : ℝ => q) continuousAt_const
  have h3 := prefix_inv_approx q q h.1 le_rfl
    (fun _ : ℝ => q) continuousAt_const (eulerPochhammerInfinity_ne_zero q h.1)
  have h4 := prefix_inv_approx q q h.1 le_rfl
    (fun t : ℝ => -((t:ℂ)*a*q)) (by fun_prop)
    (by simpa only [Complex.ofReal_one,one_mul] using regInfA q a h)
  have h5 := prefix_inv_approx q q h.1 le_rfl
    (fun t : ℝ => -((t:ℂ)*q/a)) (by fun_prop)
    (by simpa only [Complex.ofReal_one,one_mul] using regInfB q a h)
  exact approx_mul (approx_mul (approx_mul (approx_mul h1 h2) h3) h4) h5

-- The finite Bailey identity at A=1. This uses the removable unit pair
-- above and applies the two nonsingular transforms at the endpoint itself.
private noncomputable def rowAlpha (q a : ℂ) (n : ℕ) : ℂ :=
  if n=0 then 1 else paired q a n

private theorem rowAlpha_succ (q a : ℂ) (n : ℕ) :
    rowAlpha q a (n+1) = paired q a (n+1) := by simp [rowAlpha]

private theorem signedAlpha (q a : ℂ) (h : Domain q a) (n : ℕ) :
    (-1:ℂ)^n*alpha 1 (-a) (-(1/a)) q n = rowAlpha q a n := by
  cases n with
  | zero =>
    have ha := plusA q a h 0
    have hb := plusB q a h 0
    simp only [zpow_zero,mul_one] at ha hb
    have hr : ratio (-a) (-(1/a)) q 0 = 1 := by
      unfold ratio
      simp only [pow_zero, mul_one, sub_neg_eq_add]
      exact div_self (mul_ne_zero ha hb)
    have hu : unitExt 1 q 0 = 1 := by
      simp [unitExt, vwpContinuation, poch, Upstream.finiteQPoch_zero]
    simp [alpha, hu, rowAlpha]
    simpa only [one_div] using hr
  | succ n =>
    let k := n+1
    have hratio : ratio (-a) (-(1/a)) q k = R a (q^k) := by
      unfold ratio R H
      simp only [sub_neg_eq_add,neg_mul]
      ring
    have hsign : (-1:ℂ)^k*(-1:ℂ)^k=1 := by rw [← mul_pow]; norm_num
    have hp : q^k*q^Nat.choose k 2 = q^RNotesQseries.triangular k := by
      rw [← pow_add]
      congr 1
      change k+Nat.choose k 2=k*(k+1)/2
      rw [RNotes.forward_triangular_eq_choose_add]
      omega
    change (-1:ℂ)^k*alpha 1 (-a) (-(1/a)) q k = paired q a k
    unfold alpha
    rw [hratio,show unitExt 1 q k =
      (1+q^k)*((-1:ℂ)^k*q^Nat.choose k 2) from extEven q h.1 n]
    calc
      _ = (1+q^k)*R a (q^k)*(((-1:ℂ)^k*(-1:ℂ)^k)*(q^k*q^Nat.choose k 2)) := by ring
      _ = _ := by rw [hsign,hp,one_mul]; unfold paired pos; ring

private noncomputable def normalizer (q : ℂ) (N : ℕ) : ℂ :=
  poch q q N * poch q (q^2) N / poch (-1) q N

private noncomputable def alphaK (q : ℂ) (N k : ℕ) : ℂ :=
  normalizer q N / (poch q q (N-k)*poch q q (N+k))

open RNotes.PartII.Chapter05.Entry_5_4_3

private theorem finite_boundary (q a : ℂ) (h : Domain q a) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), betaBoundaryKernel q N k *
      (-1:ℂ)^k*fixedCoeff q a k) =
    ∑ k ∈ Finset.range (N+1), alphaK q N k * rowAlpha q a k := by
  have hq := h.1
  have hq0 := h.2.1
  have ha0 := h.2.2.1
  have hQ (n : ℕ) : poch q q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  have hO (n : ℕ) : poch q (q^2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q^2) hq (diskpow q hq 2 (by decide)) n
  have hM (n : ℕ) : poch (-1) q n ≠ 0 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.finiteQPoch_neg_one_ne_zero q hq n
  have hb (n : ℕ) : poch (-a) q n ≠ 0 := by
    simpa only [pow_zero,mul_one] using regAq q a h 0 n
  have hc (n : ℕ) : poch (-(1/a)) q n ≠ 0 := by
    simpa only [pow_zero] using regBq q a h 0 n
  have hbQ (n : ℕ) : poch ((-a)*q) q n ≠ 0 := by
    simpa only [pow_one,neg_mul] using regAq q a h 1 n
  have hcpar : (-(1/a))*q= -(q/a) := by ring
  have hcQ (n : ℕ) : poch ((-(1/a))*q) q n ≠ 0 := by
    rw [hcpar]
    simpa only [pow_one] using regBq q a h 1 n
  let B : ℕ → ℂ := fun n => 1/(poch (-(a*q)) q n*poch (-(q/a)) q n)
  have hseed : Upstream.Bailey.IsPairUpTo 1 q (alpha 1 (-a) (-(1/a)) q) B N := by
    intro n hn
    change B n = Upstream.Bailey.Beta 1 q (alpha 1 (-a) (-(1/a)) q) n
    rw [beta_expansion]
    have hh := seedPair 1 (-a) (-(1/a)) q hq hq0 (by norm_num)
      (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr (div_ne_zero one_ne_zero ha0))
      (by field_simp [ha0] <;> ring) (by simpa only [one_mul] using hq)
      hb hc hbQ hcQ n (extPair_one q hq hq0 n)
    simpa only [B,neg_mul,hcpar] using hh.symm
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq q (n:=2) (by decide)
  have hd0 : d ≠ 0 := by
    intro hz
    apply hq0
    rw [← hd,hz]
    norm_num
  have hdn : ‖d‖ < 1 := by
    have hn := congrArg norm hd
    rw [norm_pow] at hn
    by_contra! hh
    nlinarith [norm_nonneg d]
  have hp : 1*q/d=d := by
    apply (div_eq_iff hd0).2
    rw [one_mul,← hd]
    ring
  have hm : 1*q/(-d)= -d := by
    apply (div_eq_iff (neg_ne_zero.mpr hd0)).2
    rw [one_mul,← hd]
    ring
  have hbal : 1*q/(d*(-d))=(-1:ℂ) := by
    apply (div_eq_iff (mul_ne_zero hd0 (neg_ne_zero.mpr hd0))).2
    rw [one_mul,← hd]
    ring
  have hD (n : ℕ) : poch d q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one d q hdn hq n
  have hE (n : ℕ) : poch (-d) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-d) q (by simpa only [norm_neg] using hdn) hq n
  have hprod (n : ℕ) : poch d q n*poch (-d) q n=poch q (q^2) n := by
    rw [finiteQPoch_mul_neg,hd]
  have hreg := transformRegular_of_endpoints 1 q d (-d) N one_ne_zero hq0
    hd0 (neg_ne_zero.mpr hd0) (hQ N) (by simpa only [one_mul] using hQ (2*N+1))
    (hD N) (hE N) (by rw [hp]; exact hD N) (by rw [hm]; exact hE N)
    (by rw [hbal]; exact hM (N+1))
  have hpair := transformPairUpTo 1 q d (-d) (alpha 1 (-a) (-(1/a)) q) B N
    hseed hreg N le_rfl
  have hAlpha (k : ℕ) : Upstream.Bailey.TransformAlpha 1 q d (-d)
      (alpha 1 (-a) (-(1/a)) q) k = rowAlpha q a k := by
    unfold Upstream.Bailey.TransformAlpha RNotesQseries.PartII.Ch09.BaileyTransformAlpha
    rw [hp,hm,hbal]
    change poch d q k*poch (-d) q k*(-1:ℂ)^k /
      (poch d q k*poch (-d) q k)*alpha 1 (-a) (-(1/a)) q k = _
    have he : poch d q k*poch (-d) q k*(-1:ℂ)^k /
        (poch d q k*poch (-d) q k)=(-1:ℂ)^k := by
      field_simp [hD k,hE k]
    rw [he,signedAlpha q a h k]
  change RNotesQseries.PartII.Ch09.BaileyTransformBeta 1 q d (-d) B N =
    Upstream.Bailey.Beta 1 q
      (Upstream.Bailey.TransformAlpha 1 q d (-d) (alpha 1 (-a) (-(1/a)) q)) N at hpair
  rw [RNotesQseries.PartII.Ch09.BaileyTransformBeta_eq_sum_coeff,
    beta_expansion] at hpair
  simp only [hAlpha,one_mul] at hpair
  calc
    _ = normalizer q N*(∑ k ∈ Finset.range (N+1),
        RNotesQseries.PartII.Ch09.baileyTransformCoeff 1 q d (-d) N k*B k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hba : poch (-(a*q)) q k ≠ 0 := by
        simpa only [pow_one] using regAq q a h 1 k
      have hbc : poch (-(q/a)) q k ≠ 0 := by
        simpa only [pow_one] using regBq q a h 1 k
      unfold betaBoundaryKernel normalizer fixedCoeff
        RNotesQseries.PartII.Ch09.baileyTransformCoeff
      rw [hp,hm,hbal,← RNotesQseries.qPoch_q_eq_qPochhammer]
      change poch q q N / poch q q (N-k) * poch (-1) q (N-k) /
          poch (-1) q N * (-1:ℂ)^k *
          (poch q (q^2) k / (poch (-(a*q)) q k*poch (-(q/a)) q k)) =
        (poch q q N*poch q (q^2) N/poch (-1) q N) *
          ((poch d q k*poch (-d) q k*(-1:ℂ)^k*poch (-1) q (N-k)) /
            (poch d q N*poch (-d) q N*poch q q (N-k))*B k)
      rw [hprod k,hprod N]
      dsimp only [B]
      field_simp [hQ (N-k),hO N,hM N,hba,hbc] <;> ring
    _ = normalizer q N*(∑ k ∈ Finset.range (N+1),
        rowAlpha q a k/(poch q q (N-k)*poch q q (N+k))) := by rw [hpair]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      unfold alphaK
      simp only [div_eq_mul_inv]
      ring

private theorem rowAlpha_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (rowAlpha q a) := by
  apply (summable_nat_add_iff 1).1
  exact ((summable_nat_add_iff 1).2 (pairedSummable q a hq)).congr
    (fun n => (rowAlpha_succ q a n).symm)

private theorem rowAlpha_bilateral (q a : ℂ) (h : Domain q a) :
    (∑' n : ℕ, rowAlpha q a n) = ∑' n : ℤ, bilat q a n := by
  have hp := posSummable q a h.1
  have hn : Summable (fun n : ℕ => q^(n+1)*pos q a (n+1)) :=
    (summable_nat_add_iff 1).2 (negSummable q a h.1)
  have ht : Summable (fun n : ℕ => pos q a (n+1)) :=
    (summable_nat_add_iff 1).2 hp
  have heq : bilat q a = Int.rec (motive := fun _ => ℂ) (pos q a)
      (fun n => q^(n+1)*pos q a (n+1)) := by
    funext n
    cases n with
    | ofNat n => exact bilat_pos q a n
    | negSucc n => first | exact bilat_neg q a h (n+1) | (have hsimpa_aux := bilat_neg q a h (n+1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := bilat_neg q a h (n+1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using bilat_neg q a h (n+1)) | simpa only [Int.negSucc_eq] using bilat_neg q a h (n+1)
  have hcomb : (∑' n : ℕ, (pos q a (n+1)+q^(n+1)*pos q a (n+1))) =
      ∑' n : ℕ, rowAlpha q a (n+1) := by
    apply tsum_congr
    intro n
    rw [rowAlpha_succ]
    unfold paired
    ring
  rw [heq,tsum_int_rec hp hn,hp.tsum_eq_zero_add,posZero q a h,
    add_assoc,← ht.tsum_add hn,hcomb,(rowAlpha_summable q a h.1).tsum_eq_zero_add]
  simp [rowAlpha]

-- Uniform boundedness of the finite alpha row is independent of the
-- coefficient k; only the fixed summable rowAlpha is used as a majorant.
private theorem alpha_boundary_limit (q a : ℂ) (h : Domain q a) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N+1), alphaK q N k*rowAlpha q a k)
      atTop (𝓝 (pinf q (q^2)/(2*pinf (q^2) (q^2))*(∑' n : ℕ, rowAlpha q a n))) := by
  have hq := h.1
  let Q := pinf q q
  let O := pinf q (q^2)
  let M := pinf (-1) q
  let E := pinf (q^2) (q^2)
  have hQ : Q ≠ 0 := eulerPochhammerInfinity_ne_zero q hq
  have hneg : pinf (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa only [norm_neg] using hq) hq
  have hMrel : M=2*pinf (-q) q := by
    dsimp only [M]
    have hh := qPochhammerInfinity_eq_finite_mul_shift (-1) q hq 1
    norm_num [Upstream.finiteQPoch] at hh ⊢
    exact hh
  have hM : M ≠ 0 := by rw [hMrel]; exact mul_ne_zero (by norm_num) hneg
  have hErel : Q*pinf (-q) q=E := qPochhammerInfinity_mul_neg q q hq
  have hn : Tendsto (normalizer q) atTop (𝓝 (Q*O/M)) :=
    ((tendsto_finiteQPoch_atTop q q hq).mul
      (tendsto_finiteQPoch_atTop q (q^2) (diskpow q hq 2 (by decide)))).div
      (tendsto_finiteQPoch_atTop (-1) q hq) hM
  have hscalar : (Q*O/M)/(Q*Q)=O/(2*E) := by
    rw [hMrel,← hErel]
    field_simp [hQ,hneg] <;> ring
  obtain ⟨D,hDb⟩ := (Metric.isBounded_range_of_tendsto _ hn).exists_norm_le
  have hD0 : 0 ≤ D := (norm_nonneg (normalizer q 0)).trans (hDb _ ⟨0,rfl⟩)
  obtain ⟨B,hB⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq hQ
  have hB0 : 0 ≤ B := (norm_nonneg ((poch q q 0)⁻¹)).trans (hB 0)
  let K : ℕ → ℕ → ℂ := fun N k => if k ≤ N then alphaK q N k else 0
  have hK (N k : ℕ) : ‖K N k‖ ≤ D*B*B := by
    dsimp only [K]
    split_ifs
    · simp only [alphaK,div_eq_mul_inv,mul_inv_rev,norm_mul]
      calc
        _ ≤ D*(B*B) :=
          mul_le_mul (hDb _ ⟨N,rfl⟩)
            (mul_le_mul (hB (N+k)) (hB (N-k)) (norm_nonneg _) hB0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hD0
        _ = _ := by ring
    · simpa only [norm_zero] using mul_nonneg (mul_nonneg hD0 hB0) hB0
  have hpoint (k : ℕ) : Tendsto (fun N : ℕ => K N k) atTop (𝓝 (O/(2*E))) := by
    have hP := tendsto_finiteQPoch_atTop q q hq
    have hs := hP.comp (Filter.tendsto_sub_atTop_nat k)
    have ht := hP.comp (Filter.tendsto_add_atTop_nat k)
    have hh := hn.div (hs.mul ht) (mul_ne_zero hQ hQ)
    rw [hscalar] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    change normalizer q N / (poch q q (N-k)*poch q q (N+k)) = K N k
    simp only [K, if_pos hN, alphaK]
  have hsum := rowAlpha_summable q a hq
  have hlimit : Tendsto (fun N : ℕ => ∑' k : ℕ, K N k*rowAlpha q a k)
      atTop (𝓝 (∑' k : ℕ, (O/(2*E))*rowAlpha q a k)) := by
    apply tendsto_tsum_of_dominated_convergence (hsum.norm.mul_left (D*B*B))
    · intro k
      exact (hpoint k).mul_const _
    · exact Eventually.of_forall fun N k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK N k) (norm_nonneg _)
  rw [tsum_mul_left] at hlimit
  apply hlimit.congr'
  apply Eventually.of_forall
  intro N
  change (∑' k : ℕ, K N k*rowAlpha q a k) =
    ∑ k ∈ Finset.range (N+1), alphaK q N k*rowAlpha q a k
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ N := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
    simp only [K,if_pos hle]
  · intro k hk
    have hle : ¬ k ≤ N := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
    simp only [K,if_neg hle,zero_mul]

private theorem common_limit_value (q a : ℂ) (h : Domain q a) :
    coeffLimit q a 1/2 + (∑' n : ℕ, (-1:ℂ)^n*(coeff q a 1 n-coeffLimit q a 1)) =
      pinf q (q^2)/(2*pinf (q^2) (q^2))*(∑' n : ℤ, bilat q a n) := by
  obtain ⟨C,hC,hCb⟩ := (coeff_approx q a h).estimate
  have he : Summable (fun n => coeff q a 1 n-coeffLimit q a 1) :=
    approx_error_summable h.1 (fun n => (hCb.self_of_nhds n).2.2)
  have hl := RNotes.PartII.Chapter06.Entry_6_4_6_AbelBridge.betaBoundary_constant_add_summable
    q h.1 (coeff q a 1) (coeffLimit q a 1) he
  have hr := alpha_boundary_limit q a h
  rw [rowAlpha_bilateral q a h] at hr
  apply tendsto_nhds_unique hl
  apply hr.congr'
  apply Eventually.of_forall
  intro N
  change (∑ k ∈ Finset.range (N+1), alphaK q N k*rowAlpha q a k) =
    ∑ k ∈ Finset.range (N+1), betaBoundaryKernel q N k*(-1:ℂ)^k*coeff q a 1 k
  rw [← finite_boundary q a h N]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_one q a h k]

/-- The Abel regularization (12.3.6) of the divergent series. -/
theorem abel_regularization (q a : ℂ) (h : Domain q a) :
    Tendsto (fun α : ℝ => ∑' n : ℕ, (-1 : ℂ) ^ n * poch ((α : ℂ) * q) q n *
        poch q (q ^ 2) n * (α : ℂ) ^ n /
        (poch q q n * poch (-((α : ℂ) * a * q)) q n * poch (-((α : ℂ) * q / a)) q n))
      (𝓝[<] 1)
      (𝓝 (pinf q (q ^ 2) / (2 * pinf (q ^ 2) (q ^ 2)) *
        ∑' n : ℤ, (1 + 1 / a) * (1 + a) * q ^ (n * (n + 1) / 2) /
          ((1 + a * q ^ n) * (1 + q ^ n / a)))) := by
  have hl := approx_abel h.1 (coeff_approx q a h)
  rw [common_limit_value q a h] at hl
  change Tendsto _ (𝓝[Set.Iio 1] 1)
    (𝓝 (pinf q (q^2)/(2*pinf (q^2) (q^2))*(∑' n : ℤ, bilat q a n)))
  apply hl.congr'
  apply Eventually.of_forall
  intro t
  apply tsum_congr
  intro n
  have hs : (-(t:ℂ))^n = (-1:ℂ)^n*(t:ℂ)^n := by
    rw [← neg_one_mul (t:ℂ),mul_pow]
  rw [hs]
  unfold coeff
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


/-! ## Fixed-coefficient Abel regularization, including the removable orbit point

The existing analytic estimates apply to arbitrary continuous parameter paths.
We separate the constant coefficient limit from its summable error, and
evaluate the resulting Abel value by the two established Chapter 12 identities.
-/

private noncomputable def fixedB (q a Q : ℂ) (n : ℕ) : ℂ :=
  poch q (q^2) n * (poch (-(a*Q)) Q n)⁻¹ * (poch (-(Q/a)) Q n)⁻¹

private noncomputable def fixedL (q a Q : ℂ) : ℂ :=
  pinf q (q^2) * (pinf (-(a*Q)) Q)⁻¹ * (pinf (-(Q/a)) Q)⁻¹

private theorem fixedB_eq (q a Q : ℂ) (n : ℕ) :
    fixedB q a Q n =
      poch q (q^2) n / (poch (-(a*Q)) Q n * poch (-(Q/a)) Q n) := by
  simp only [fixedB, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem fixedL_eq (q a Q : ℂ) :
    fixedL q a Q =
      pinf q (q^2) / (pinf (-(a*Q)) Q * pinf (-(Q/a)) Q) := by
  simp only [fixedL, div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def fixedValue (q a : ℂ) : ℂ :=
  fixedL q a q / 2 +
    (∑' n : ℕ, (-1:ℂ)^n * (fixedB q a q n - fixedL q a q))

private noncomputable def squareWeight (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n^2)

private noncomputable def fixedSource (q a : ℂ) : ℂ :=
  ∑' n : ℕ, squareWeight q n * fixedB q a (q^2) n

private noncomputable def fixedCorrection (q a : ℂ) : ℂ :=
  fixedL q a q * ramPhi (-q) / 2

private theorem fixedSource_term (q a : ℂ) (n : ℕ) :
    squareWeight q n * fixedB q a (q^2) n =
      (-1:ℂ)^n * poch q (q^2) n * q^(n^2) /
        (poch (-(a*q^2)) (q^2) n * poch (-(q^2/a)) (q^2) n) := by
  rw [fixedB_eq]
  simp only [squareWeight,div_eq_mul_inv]
  ring

private theorem fixedCorrection_eq (q a : ℂ) :
    fixedCorrection q a =
      pinf q (q^2) * ramPhi (-q) /
        (2 * pinf (-(a*q)) q * pinf (-(q/a)) q) := by
  rw [fixedCorrection, fixedL_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem norm_sq_le (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ ≤ ‖q‖ := by
  rw [norm_pow,pow_two]
  exact mul_le_of_le_one_right (norm_nonneg q) hq.le

-- Unlike coeff_approx, this only requires nonzero infinite products
-- at the endpoint; it allows a = -1 and q = 0.
private theorem fixed_path_approx (q Q : ℂ) (hq : ‖q‖ < 1)
    (hQ : ‖Q‖ < 1) (hle : ‖Q‖ ≤ ‖q‖)
    (p : ℝ → ℂ) (hp : ContinuousAt p 1) (hp0 : p 1 ≠ 0)
    (hA : pinf (-(p 1*Q)) Q ≠ 0) (hB : pinf (-(Q/p 1)) Q ≠ 0) :
    Approx q (fun t n => fixedB q (p t) Q n) (fun t => fixedL q (p t) Q) := by
  have hN := prefix_approx q (q^2) (diskpow q hq 2 (by decide))
    (norm_sq_le q hq) (fun _ : ℝ => q) continuousAt_const
  have hcA : ContinuousAt (fun t : ℝ => -(p t*Q)) 1 :=
    (hp.mul continuousAt_const).neg
  have hcB : ContinuousAt (fun t : ℝ => -(Q/p t)) 1 :=
    (continuousAt_const.div hp hp0).neg
  have h1 := prefix_inv_approx q Q hQ hle (fun t => -(p t*Q)) hcA hA
  have h2 := prefix_inv_approx q Q hQ hle (fun t => -(Q/p t)) hcB hB
  exact approx_mul (approx_mul hN h1) h2

private theorem fixed_approx (q a Q : ℂ) (hq : ‖q‖ < 1)
    (hQ : ‖Q‖ < 1) (hle : ‖Q‖ ≤ ‖q‖) (ha : a ≠ 0)
    (hA : pinf (-(a*Q)) Q ≠ 0) (hB : pinf (-(Q/a)) Q ≠ 0) :
    Approx q (fun _ n => fixedB q a Q n) (fun _ => fixedL q a Q) :=
  fixed_path_approx q Q hq hQ hle (fun _ => a) continuousAt_const ha hA hB

private theorem squareWeight_norm (q : ℂ) (n : ℕ) :
    ‖squareWeight q n‖ = ‖q‖^(n^2) := by
  simp only [squareWeight,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

private theorem squareWeight_bound (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖squareWeight q n‖ ≤ ‖q‖^n := by
  rw [squareWeight_norm]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.zero_le n]

private theorem fixed_source_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hA : pinf (-(a*q^2)) (q^2) ≠ 0)
    (hB : pinf (-(q^2/a)) (q^2) ≠ 0) :
    Summable (fun n => squareWeight q n * fixedB q a (q^2) n) := by
  obtain ⟨C,hC,hb⟩ := (fixed_approx q a (q^2) hq
    (diskpow q hq 2 (by decide)) (norm_sq_le q hq) ha hA hB).estimate
  have hb' : ∀ n : ℕ, ‖fixedB q a (q^2) n‖ ≤ C := fun n =>
    (hb.self_of_nhds n).1
  apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul (squareWeight_bound q hq n) (hb' n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)

private theorem fixed_error_summable (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hA : pinf (-(a*q)) q ≠ 0) (hB : pinf (-(q/a)) q ≠ 0) :
    Summable (fun n => fixedB q a q n - fixedL q a q) := by
  obtain ⟨C,hC,hb⟩ := (fixed_approx q a q hq hq le_rfl ha hA hB).estimate
  exact approx_error_summable hq (fun n => (hb.self_of_nhds n).2.2)

private theorem fixed_value_regular (q a : ℂ) (h : Domain q a) :
    fixedValue q a = fixedSource q a - fixedCorrection q a := by
  have he (n : ℕ) : coeff q a 1 n = fixedB q a q n := by
    rw [coeff_one q a h n, fixedB_eq]
    rfl
  have hl : coeffLimit q a 1 = fixedL q a q := by
    simp only [coeffLimit,fixedL,Complex.ofReal_one,one_mul]
    calc
      _ = (pinf q q * (pinf q q)⁻¹) * pinf q (q^2) *
          (pinf (-(a*q)) q)⁻¹ * (pinf (-(q/a)) q)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ (eulerPochhammerInfinity_ne_zero q h.1),one_mul]
  have hv := common_limit_value q a h
  simp_rw [he,hl] at hv
  change fixedValue q a = _ at hv
  have hs := RNotes.PartI.Chapter12.Entry_12_3_4.entry_12_3_4 q a h
  have hS : fixedSource q a =
      pinf q (q^2)/(2*pinf (q^2) (q^2))*(∑' n : ℤ, bilat q a n) +
        fixedCorrection q a := by
    rw [fixedSource, fixedCorrection_eq]
    simp_rw [fixedSource_term]
    exact hs
  linear_combination hv - hS

-- Continuity of the finite coefficient family and its limiting coefficient
-- yields continuity of the Abel value itself, via the uniform error bound.
private theorem fixed_value_path (q : ℂ) (hq : ‖q‖ < 1)
    (p : ℝ → ℂ)
    (hp : Approx q (fun t n => fixedB q (p t) q n) (fun t => fixedL q (p t) q)) :
    Tendsto (fun t : ℝ => fixedValue q (p t)) (𝓝 1) (𝓝 (fixedValue q (p 1))) := by
  obtain ⟨C,hC,hb⟩ := hp.estimate
  have herr : Tendsto
      (fun t : ℝ => ∑' n : ℕ, (-1:ℂ)^n * (fixedB q (p t) q n - fixedL q (p t) q))
      (𝓝 1) (𝓝 (∑' n : ℕ, (-1:ℂ)^n * (fixedB q (p 1) q n - fixedL q (p 1) q))) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    · intro n
      exact ((hp.finite_cont n).tendsto.sub hp.limit_cont.tendsto).const_mul _
    · filter_upwards [hb] with t ht n
      rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact (ht n).2.2
  exact (hp.limit_cont.tendsto.div_const 2).add herr

private theorem fixed_source_path (q : ℂ) (hq : ‖q‖ < 1)
    (p : ℝ → ℂ)
    (hp : Approx q (fun t n => fixedB q (p t) (q^2) n) (fun t => fixedL q (p t) (q^2))) :
    Tendsto (fun t : ℝ => fixedSource q (p t)) (𝓝 1) (𝓝 (fixedSource q (p 1))) := by
  obtain ⟨C,hC,hb⟩ := hp.estimate
  unfold fixedSource
  apply tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C)
  · intro n
    exact (hp.finite_cont n).tendsto.const_mul _
  · filter_upwards [hb] with t ht n
    rw [norm_mul]
    exact mul_le_mul (squareWeight_bound q hq n) (ht n).1
      (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)

private theorem fixed_domain (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (ha1 : a ≠ -1)
    (hd : ∀ n : ℕ, poch (-(a*q)) q n * poch (-(q/a)) q n ≠ 0) :
    Domain q a := by
  have hA (n : ℕ) : 1+a*q^(n+1) ≠ 0 := by
    have h := qPochhammerFactor_ne_zero_of_finiteQPoch (-(a*q)) q
      (fun m => left_ne_zero_of_mul (hd m)) n
    have he : qPochhammerFactor (-(a*q)) q n = 1+a*q^(n+1) := by
      rw [qPochhammerFactor,pow_succ']
      ring
    rw [he] at h
    exact h
  have hB (n : ℕ) : 1+q^(n+1)/a ≠ 0 := by
    have h := qPochhammerFactor_ne_zero_of_finiteQPoch (-(q/a)) q
      (fun m => right_ne_zero_of_mul (hd m)) n
    have he : qPochhammerFactor (-(q/a)) q n = 1+q^(n+1)/a := by
      rw [qPochhammerFactor,pow_succ']
      ring
    rw [he] at h
    exact h
  refine ⟨hq,hq0,ha,?_⟩
  intro k hk
  cases k with
  | ofNat n =>
    change a = -(q^(n:ℤ)) at hk
    rw [zpow_natCast] at hk
    cases n with
    | zero => exact ha1 (by simpa only [pow_zero] using hk)
    | succ n =>
      apply hB n
      rw [hk,div_neg,div_self (pow_ne_zero (n+1) hq0)]
      ring
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast] at hk
    apply hA n
    rw [hk,neg_mul,inv_mul_cancel₀ (pow_ne_zero (n+1) hq0)]
    ring

-- The radial path -t, ||q|| < t < 1 avoids the whole excluded orbit.
private theorem negative_path_domain (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (t : ℝ) (ht : ‖q‖ < t) (ht1 : t < 1) :
    Domain q (-(t:ℂ)) := by
  have ht0 : 0 < t := (norm_nonneg q).trans_lt ht
  have hcast : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  refine ⟨hq,hq0,neg_ne_zero.mpr hcast,?_⟩
  intro k hk
  have hnorm : ‖q^k‖ = t := by
    have h := congrArg norm hk
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] using h.symm
  cases k with
  | ofNat n =>
    change ‖q^(n:ℤ)‖ = t at hnorm
    rw [zpow_natCast,norm_pow] at hnorm
    cases n with
    | zero => rw [pow_zero] at hnorm; linarith
    | succ n =>
      have hle : ‖q‖^(n+1) ≤ ‖q‖ := by
        calc
          _ ≤ ‖q‖^(1:ℕ) := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          _ = _ := pow_one _
      linarith
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast,norm_inv] at hnorm
    have hn := diskpow q hq (n+1) (by omega)
    have hpos : ‖q^(n+1)‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr (pow_ne_zero _ hq0))
    have hm : ‖q^(n+1)‖ * t = 1 := by
      rw [← hnorm,mul_inv_cancel₀ hpos]
    have hle := mul_le_of_le_one_right (norm_nonneg (q^(n+1))) ht1.le
    linarith

private theorem fixed_value_at_neg_one (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    fixedValue q (-1) = fixedSource q (-1) - fixedCorrection q (-1) := by
  let p : ℝ → ℂ := fun t => -(t:ℂ)
  have hp : ContinuousAt p 1 := by dsimp [p]; fun_prop
  have hpa : p 1 = -1 := by simp [p]
  have hp0 : p 1 ≠ 0 := by rw [hpa]; norm_num
  have hQ := diskpow q hq 2 (by decide)
  have hA (Q : ℂ) (hQ : ‖Q‖ < 1) : pinf (-(p 1*Q)) Q ≠ 0 := by
    rw [hpa,show -((-1:ℂ)*Q)=Q by ring]
    exact eulerPochhammerInfinity_ne_zero Q hQ
  have hB (Q : ℂ) (hQ : ‖Q‖ < 1) : pinf (-(Q/p 1)) Q ≠ 0 := by
    rw [hpa, div_neg, div_one, neg_neg]
    exact eulerPochhammerInfinity_ne_zero Q hQ
  have hodd := fixed_path_approx q q hq hq le_rfl p hp hp0 (hA q hq) (hB q hq)
  have heven := fixed_path_approx q (q^2) hq hQ (norm_sq_le q hq)
    p hp hp0 (hA (q^2) hQ) (hB (q^2) hQ)
  have hv := (fixed_value_path q hq p hodd).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hs := (fixed_source_path q hq p heven).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hc : Tendsto (fun t : ℝ => fixedCorrection q (p t))
      (𝓝[Set.Iio 1] 1) (𝓝 (fixedCorrection q (p 1))) := by
    exact ((hodd.limit_cont.tendsto.mul_const (ramPhi (-q))).div_const 2).mono_left
      nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[Set.Iio 1] 1,
      fixedValue q (p t) = fixedSource q (p t) - fixedCorrection q (p t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hq).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))] with t ht1 ht
    exact fixed_value_regular q (p t) (negative_path_domain q hq hq0 t ht ht1)
  have hh := tendsto_nhds_unique (hv.congr' he) (hs.sub hc)
  simpa only [hpa] using hh

private theorem fixed_value_at_zero (a : ℂ) :
    fixedValue 0 a = fixedSource 0 a - fixedCorrection 0 a := by
  have hP (Q : ℂ) (n : ℕ) : poch 0 Q n = 1 :=
    RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter Q n
  have hI (Q : ℂ) : pinf 0 Q = 1 := by
    simp [pinf,qPochhammerInfinity,qPochhammerFactor]
  have hb (Q : ℂ) (hQ : Q=0) (n : ℕ) : fixedB 0 a Q n = 1 := by
    subst Q
    simp only [fixedB,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
      zero_div,neg_zero,hP,inv_one,mul_one]
  have hl : fixedL 0 a 0 = 1 := by
    simp only [fixedL,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
      zero_div,neg_zero,hI,inv_one,mul_one]
  have hphi : ramPhi 0=1 := by
    unfold ramPhi
    rw [tsum_eq_single 0]
    · norm_num
    · intro n hn
      have hab : n.natAbs ≠ 0 := by
        intro h0
        apply hn
        exact Int.natAbs_eq_zero.mp h0
      exact zero_pow (pow_ne_zero 2 hab)
  have hsrc : fixedSource 0 a = 1 := by
    unfold fixedSource
    rw [tsum_eq_single 0]
    · rw [show (0:ℂ)^2=0 by norm_num, hb 0 rfl]
      norm_num [squareWeight]
    · intro n hn
      have hp : n^2 ≠ 0 := pow_ne_zero 2 hn
      simp only [squareWeight,zero_pow hp,mul_zero,zero_mul]
  rw [hsrc,fixedCorrection,fixedValue,hl]
  simp only [hb 0 rfl,sub_self,mul_zero,tsum_zero,add_zero,neg_zero,hphi,one_mul]
  norm_num

/-- Fixed-coefficient Abel interpretation of (12.3.5), with the weaker
finite/infinite product hypotheses of the platform formulation. -/
theorem fixed_abel_regularization (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, poch (-(a*q^2)) (q^2) n * poch (-(q^2/a)) (q^2) n ≠ 0)
    (hd1 : ∀ n : ℕ, poch (-(a*q)) q n * poch (-(q/a)) q n ≠ 0)
    (hd2 : pinf (-(a*q)) q * pinf (-(q/a)) q ≠ 0) :
    let s0 : ℕ → ℂ := fun n =>
      (-1:ℂ)^n * poch q (q^2) n * q^(n^2) /
        (poch (-(a*q^2)) (q^2) n * poch (-(q^2/a)) (q^2) n)
    let t : ℕ → ℂ := fun n =>
      (-1:ℂ)^n * poch q (q^2) n /
        (poch (-(a*q)) q n * poch (-(q/a)) q n)
    Summable s0 ∧ ¬ Summable t ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n : ℕ => t n * (x:ℂ)^n)) ∧
      Tendsto (fun x : ℝ => ∑' n : ℕ, t n * (x:ℂ)^n)
        (𝓝[Set.Iio 1] 1)
        (𝓝 ((∑' n : ℕ, s0 n) -
          pinf q (q^2) * ramPhi (-q) /
            (2 * pinf (-(a*q)) q * pinf (-(q/a)) q))) := by
  have hQ := diskpow q hq 2 (by decide)
  have hA2 := qPochhammerInfinity_ne_zero_of_finiteQPoch (-(a*q^2)) (q^2) hQ
    (fun n => left_ne_zero_of_mul (hd0 n))
  have hB2 := qPochhammerInfinity_ne_zero_of_finiteQPoch (-(q^2/a)) (q^2) hQ
    (fun n => right_ne_zero_of_mul (hd0 n))
  have hA := left_ne_zero_of_mul hd2
  have hB := right_ne_zero_of_mul hd2
  have he := fixed_error_summable q a hq ha hA hB
  have hL : fixedL q a q ≠ 0 := by
    rw [fixedL_eq]
    exact div_ne_zero (qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hQ) hd2
  have hvalue : fixedValue q a = fixedSource q a - fixedCorrection q a := by
    by_cases hq0 : q=0
    · subst q
      exact fixed_value_at_zero a
    by_cases ha1 : a = -1
    · subst a
      exact fixed_value_at_neg_one q hq hq0
    exact fixed_value_regular q a (fixed_domain q a hq hq0 ha ha1 hd1)
  have ht (n : ℕ) : (-1:ℂ)^n * fixedB q a q n =
      (-1:ℂ)^n * poch q (q^2) n /
        (poch (-(a*q)) q n * poch (-(q/a)) q n) := by
    rw [fixedB_eq,mul_div_assoc]
  dsimp only
  refine ⟨(fixed_source_summable q a hq ha hA2 hB2).congr (fixedSource_term q a), ?_, ?_, ?_⟩
  · intro hs
    have hconv : Tendsto (fixedB q a q) atTop (𝓝 (fixedL q a q)) := by
      have h := he.tendsto_atTop_zero.add_const (fixedL q a q)
      change Tendsto (fun n : ℕ => fixedB q a q n) atTop (𝓝 (fixedL q a q))
      simpa only [sub_add_cancel,zero_add] using h
    have hz := hs.tendsto_atTop_zero.norm
    have hn : Tendsto (fun n : ℕ => ‖(-1:ℂ)^n * poch q (q^2) n /
        (poch (-(a*q)) q n * poch (-(q/a)) q n)‖) atTop (𝓝 ‖fixedL q a q‖) := by
      apply hconv.norm.congr
      intro n
      rw [← ht n,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact hL (norm_eq_zero.mp (tendsto_nhds_unique hn (by simpa only [norm_zero] using hz)))
  · intro x hx hx1
    apply (summable_alternating_abel (fixedB q a q) (fixedL q a q) he x hx hx1).congr
    intro n
    rw [← ht n,show (-(x:ℂ))^n = (-1:ℂ)^n*(x:ℂ)^n by rw [← neg_one_mul (x:ℂ),mul_pow]]
    ring
  · have h := tendsto_alternating_abel (fixedB q a q) (fixedL q a q) he
    change Tendsto _ (𝓝[Set.Iio 1] 1) (𝓝 (fixedValue q a)) at h
    rw [hvalue,fixedSource,fixedCorrection_eq] at h
    simp_rw [fixedSource_term] at h
    apply h.congr'
    exact Eventually.of_forall (fun x => by
      apply tsum_congr
      intro n
      rw [← ht n,show (-(x:ℂ))^n = (-1:ℂ)^n*(x:ℂ)^n by rw [← neg_one_mul (x:ℂ),mul_pow]]
      ring)

end RNotes.PartI.Chapter12.Entry_12_3_3


