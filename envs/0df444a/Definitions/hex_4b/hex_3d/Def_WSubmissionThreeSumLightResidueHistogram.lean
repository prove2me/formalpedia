-- Prove2me | Definitions.hex_4b.hex_3d.Def_WSubmissionThreeSumLightResidueHistogram
-- name    : WSubmissionThreeSumLightResidueHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:34:05.984302+00:00
-- url     : https://prove2.me/theorems/4b3d6b77-9c4d-5288-8131-20670fc3c0d6
-- title:
--   W module Submission.ThreeSum.LightResidueHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_67.hex_a4.Def_WSubmissionThreeSumLightResidues
import Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightHistogram
import Definitions.hex_56.hex_8d.Def_WSubmissionThreeSumCyclicFold
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Original integers to a padded signed histogram

The executable procedure first computes canonical residues of the signed
original integers and then fills the entire requested histogram capacity.
Its postcondition is the precise padded polynomial vector consumed by the
verified cyclic-convolution routine. Repeated input values remain distinct
incidences and contribute their full multiplicity.
-/

namespace ThreeSum.LightResidueHistogram

open Light Finset ThreeSum.LightResidues ThreeSum.LightHistogram
open ThreeSum.CyclicFold ThreeSum.Karatsuba

variable {lim : Limits} {P : Program} {d : ℕ}

def signedHistogram (p : ℕ) (c : ℤ) (values : ℕ → ℤ) (n : ℕ) (z : ZMod p) : ℕ :=
  Histograms.histogram (Finset.range n) (fun i => ((c * values i : ℤ) : ZMod p))
    (fun _ => 1) z

/-- Negating the original integers supplies the reversal needed by a
correlation, without a separate reverse-array operation. -/
theorem signedHistogram_neg (p : ℕ) (values : ℕ → ℤ) (n : ℕ) (z : ZMod p) :
    signedHistogram p (-1) values n z = signedHistogram p 1 values n (-z) := by
  simp only [signedHistogram, Histograms.histogram, neg_mul, one_mul, Int.cast_neg,
    neg_eq_iff_eq_neg]

theorem sum_signedHistogram {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n : ℕ) :
    (∑ z : ZMod p, signedHistogram p c values n z) = n := by
  unfold signedHistogram
  rw [Histograms.sum_histogram]
  simp

theorem residue_zmod {p : ℕ} (hp : 0 < p) (c x : ℤ) :
    (residue p c x : ZMod p) = ((c * x : ℤ) : ZMod p) := by
  unfold residue
  rw [ZMod.natCast_toNat p (Int.emod_nonneg _ (by exact_mod_cast hp.ne')),
    ZMod.intCast_mod]

theorem residue_eq_iff {p : ℕ} [NeZero p] (c x : ℤ) {r : ℕ} (hr : r < p) :
    residue p c x = r ↔ ((c * x : ℤ) : ZMod p) = (r : ZMod p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  constructor
  · intro h
    rw [← residue_zmod hp, h]
  · intro h
    rw [← residue_zmod hp] at h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (residue_lt hp c x),
      ZMod.val_natCast_of_lt hr] using hv

theorem signedHistogram_eq_count {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n r : ℕ) (hr : r < p) :
    signedHistogram p c values n (r : ZMod p) =
      count (fun i => residue p c (values i)) r n := by
  unfold signedHistogram Histograms.histogram count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [residue_eq_iff c (values i) hr]

theorem signed_count_zero {p : ℕ} (hp : 0 < p)
    (c : ℤ) (values : ℕ → ℤ) (n r : ℕ) (hr : p ≤ r) :
    count (fun i => residue p c (values i)) r n = 0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi heq
  change residue p c (values i) = r at heq
  have h := residue_lt hp c (values i)
  omega

/-- This equality holds at every index, including the zero padding. -/
theorem padded_histogram_getD {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n cap r : ℕ) :
    (padTo cap (vector p (signedHistogram p c values n))).getD r 0 =
      (count (fun i => residue p c (values i)) r n : ℤ) := by
  rw [← asPolynomial_coeff, asPolynomial_padTo, asPolynomial_coeff]
  by_cases hr : r < p
  · rw [vector_getD _ _ _ hr, signedHistogram_eq_count c values n r hr]
  · rw [List.getD_eq_default _ _ (by rw [vector_length]; omega)]
    rw [signed_count_zero (Nat.pos_of_ne_zero (NeZero.ne p)) c values n r (by omega)]
    rfl

theorem padded_histogram_bound {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) (n cap : ℕ) :
    CoeffBound (padTo cap (vector p (signedHistogram p c values n))) (n : ℤ) := by
  intro r
  rw [padded_histogram_getD, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast count_le (fun i => residue p c (values i)) r n

theorem padded_histogram_segment {p : ℕ} [NeZero p]
    (c : ℤ) (values : ℕ → ℤ) {n cap dst : ℕ} {μ : ℕ → ℤ}
    (hcap : p ≤ cap)
    (hout : ∀ r < cap, μ (dst + r) =
      (count (fun i => residue p c (values i)) r n : ℤ)) :
    Seg μ dst (padTo cap (vector p (signedHistogram p c values n))) := by
  intro r hr
  have hlen : (padTo cap (vector p (signedHistogram p c values n))).length = cap := by
    apply padTo_length
    rw [vector_length]
    exact hcap
  have hrcap : r < cap := by omega
  rw [← List.getD_eq_getElem _ 0 hr, padded_histogram_getD]
  exact hout r hrcap

/-- Arguments: source, histogram, item count, modulus, histogram capacity,
first scratch cell, remainder scratch cell, sign. -/
def body (pResidues pHistogram : ℕ) : Stmt :=
  .call pResidues [v 0, v 5, v 2, v 3, v 6, v 7] 8 ;;
  .call pHistogram [v 5, v 1, v 2, v 4] 8

def time (n cap U : ℕ) : ℕ := residuesTime n U + histogramTime n cap + 30

theorem meets {pMain pResidues pEmod pHistogram pFill : ℕ}
    (hmain : P[pMain]? = some (body pResidues pHistogram))
    (hres : P[pResidues]? = some (residuesBody pEmod))
    (hem : P[pEmod]? = some emodBody)
    (hhist : P[pHistogram]? = some (histogramBody pFill))
    (hfill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {src dst n p cap codes work U : ℕ} {c : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hp : 0 < p) (hcap : p ≤ cap)
    (hsrc : src + n ≤ codes) (hdst : dst + cap ≤ codes)
    (hcodes : codes + n ≤ work)
    (hspace : work + (Nat.log 2 (U + 1) + 2) ≤ lim.space)
    (hc : |c| ≤ 1) (hword : (4 * U + 4 * p + 16 : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src + i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src, dst, n, p, cap, codes, work, c] μ (time n cap U)
      fun _ μ' =>
        Seg μ' dst (padTo cap (vector p (signedHistogram p c (fun i => μ (src+i)) n))) ∧
          KeptBut μ μ' codes dst cap := by
  haveI : NeZero p := ⟨hp.ne'⟩
  apply Meets.of_body hmain
  unfold body time
  have hcall := residues_meets (d := d + 1) (src := src) (dst := codes)
    (n := n) (p := p) (work := work) (c := c) hres hem hw hd hp
    (by omega) hcodes hspace (by left; omega) hc hword hvalues
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, residuesTime, histogramTime, countTime, residueBudget] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨hkeys, hkept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hcall₂ := histogram_meets (d := d + 1) (src := codes) (dst := dst)
    (n := n) (p := cap) (μ := μ₁) hhist hfill
    (fun i => residue p c (μ (src + i))) hw hd
    (by omega) (by omega) (by right; omega) hkeys
    (fun i hi => (residue_lt hp c (μ (src + i))).trans_le hcap)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall₂ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall₂) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [residuesTime, histogramTime, countTime, residueBudget] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, residuesTime, histogramTime, countTime, residueBudget] <;> omega)
    on_goal -1 => (rintro _ μ₂ ⟨hcounts, hkept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨padded_histogram_segment c (fun i => μ (src + i)) hcap hcounts, ?_⟩
  intro a ⟨ha, hout⟩
  exact (hkept₂ a hout).trans (hkept₁ a ⟨by omega, by omega⟩)

def program : Program :=
  [body 1 3, residuesBody 2, emodBody, histogramBody 4, fillBody]

theorem program_meets
    {μ : ℕ → ℤ} {src dst n p cap codes work U : ℕ} {c : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hp : 0 < p) (hcap : p ≤ cap)
    (hsrc : src + n ≤ codes) (hdst : dst + cap ≤ codes)
    (hcodes : codes + n ≤ work)
    (hspace : work + (Nat.log 2 (U + 1) + 2) ≤ lim.space)
    (hc : |c| ≤ 1) (hword : (4 * U + 4 * p + 16 : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src + i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src, dst, n, p, cap, codes, work, c] μ (time n cap U)
      (fun _ μ' =>
        Seg μ' dst (padTo cap (vector p (signedHistogram p c (fun i => μ (src+i)) n))) ∧
          KeptBut μ μ' codes dst cap) := by
  exact meets rfl rfl rfl rfl rfl hw hd hp hcap hsrc hdst hcodes hspace hc hword hvalues

theorem time_bound (n cap U : ℕ) :
    time n cap U ≤ 13 * cap + 131 * n * (Nat.log 2 (U + 1) + 1) + 53 := by
  unfold time residuesTime residueBudget histogramTime countTime
  simp only [fillTime]
  nlinarith

end ThreeSum.LightResidueHistogram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


