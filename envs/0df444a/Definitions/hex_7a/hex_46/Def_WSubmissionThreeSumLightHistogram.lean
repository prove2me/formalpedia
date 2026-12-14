-- Prove2me | Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightHistogram
-- name    : WSubmissionThreeSumLightHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:25:59.240882+00:00
-- url     : https://prove2.me/theorems/7a46227f-84f5-5314-a9af-eee25aafb10a
-- title:
--   W module Submission.ThreeSum.LightHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A linear-time histogram procedure in the benchmark language

The input is an array of already computed residue indices in `[0,p)`.
The output is cleared and incremented once per input item. Multiplicities
are retained, including repeated equal residues.
-/

namespace ThreeSum.LightHistogram

open Light Finset

variable {lim : Limits} {P : Program} {d : ℕ}

def count (key : ℕ → ℕ) (r i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j => key j = r).card

@[simp] theorem count_zero (key : ℕ → ℕ) (r : ℕ) : count key r 0 = 0 := by
  simp [count]

theorem count_le (key : ℕ → ℕ) (r i : ℕ) : count key r i ≤ i := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_succ (key : ℕ → ℕ) (r i : ℕ) :
    count key r (i + 1) = count key r i + if key i = r then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases heq : key i = r
  · rw [if_pos heq, Finset.card_insert_of_notMem (by simp)]
    simp [heq]
  · simp [heq]

/-- The address is deliberately recomputed instead of stored in a temporary:
this makes the loop preserve all locals apart from its counter. -/
def countBody : Stmt :=
  .for 4 (v 2) (.store (v 1 +' M (v 0 +' v 4))
    (M (v 1 +' M (v 0 +' v 4)) +' k 1))

def countTime (n : ℕ) : ℕ := 24 * n + 6

theorem count_ends {μ : ℕ → ℤ} {loc : ℕ → ℤ} {src dst n p : ℕ}
    (key : ℕ → ℕ) (hsrc : loc 0 = src) (hdst : loc 1 = dst) (hlen : loc 2 = n)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hS : src + n ≤ lim.space) (hD : dst + p ≤ lim.space)
    (hsep : Apart src n dst p)
    (hkeys : ∀ i < n, μ (src + i) = key i)
    (hkeyLt : ∀ i < n, key i < p)
    (hzero : ∀ r < p, μ (dst + r) = 0) :
    Ends lim P d countBody ⟨loc, μ⟩ (countTime n) fun σ' =>
      (∀ r < p, σ'.mem (dst + r) = count key r n) ∧
        SameOutside μ σ'.mem dst p := by
  let Inv := fun i (μ' : ℕ → ℤ) =>
    (∀ r < p, μ' (dst + r) = count key r i) ∧ SameOutside μ μ' dst p
  unfold countBody
  apply Ends.forMem Inv n 16 (hn := by omega)
    (hT := by unfold countTime; (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact ⟨by simpa only [count_zero, Nat.cast_zero] using hzero, fun _ _ => rfl⟩
  · intro i μ' hi hI
    obtain ⟨hcnt, hsame⟩ := hI
    have hki := hkeyLt i hi
    have hread : μ' (src + i) = key i :=
      (hsame _ (by omega)).trans (hkeys i hi)
    have hcell := hcnt (key i) hki
    have hcount := count_le key (key i) i
    have hq0 : (0 : ℤ) ≤ count key (key i) i := Int.natCast_nonneg _
    have hqle : (count key (key i) i : ℤ) < n := by exact_mod_cast hcount.trans_lt hi
    have ha : (v 1 +' M (v 0 +' v 4)).val ⟨Function.update loc 4 (i : ℤ), μ'⟩ =
        ((dst + key i : ℕ) : ℤ) := by (focus
                                        try have := Std.space_le (by assumption)
                                        try have := Std.const_le (by assumption)
                                        simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread] <;> omega)
    have hv : (M (v 1 +' M (v 0 +' v 4)) +' k 1).val
        ⟨Function.update loc 4 (i : ℤ), μ'⟩ = ((count key (key i) i + 1 : ℕ) : ℤ) := by
      (focus
        try have := Std.space_le (by assumption)
        try have := Std.const_le (by assumption)
        simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread, hcell] <;> omega)
    refine Ends.storeLast ?_ (by (focus
                                   try have := Std.space_le (by assumption)
                                   try have := Std.const_le (by assumption)
                                   simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread, hcell] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    change Function.update loc 4 (i : ℤ) = Function.update loc 4 (i : ℤ) ∧
      Inv (i + 1) (Function.update μ' ((v 1 +' M (v 0 +' v 4)).val
        ⟨Function.update loc 4 (i : ℤ), μ'⟩).toNat
        ((M (v 1 +' M (v 0 +' v 4)) +' k 1).val ⟨Function.update loc 4 (i : ℤ), μ'⟩))
    rw [ha, hv, Int.toNat_natCast]
    refine ⟨rfl, ?_, ?_⟩
    · intro r hr
      rw [count_succ]
      by_cases heq : key i = r
      · subst r
        simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), hcnt r hr]
        simp [heq]
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact hsame a ha
  · intro μ' hI
    exact hI
  · intro i μ' hi hI
    simp [hlen]

def histogramBody (pFill : ℕ) : Stmt :=
  .call pFill [v 1, v 3, k 0] 5 ;; countBody

def histogramTime (n p : ℕ) : ℕ := fillTime p + countTime n + 5

/-- Actual clearing, incrementing, and memory-preservation contract. -/
theorem histogram_meets {pHist pFill : ℕ}
    (hp : P[pHist]? = some (histogramBody pFill))
    (hfill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {src dst n p : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hS : src + n ≤ lim.space) (hD : dst + p ≤ lim.space)
    (hsep : Apart src n dst p)
    (hkeys : ∀ i < n, μ (src + i) = key i)
    (hkeyLt : ∀ i < n, key i < p) :
    Meets lim P pHist d [(src : ℤ), dst, n, p] μ (histogramTime n p) fun _ μ' =>
      (∀ r < p, μ' (dst + r) = count key r n) ∧ SameOutside μ μ' dst p := by
  apply Meets.of_body hp
  unfold histogramBody histogramTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (fill_meets hfill (μ := μ) (x := 0) hw hD _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (fill_meets hfill (μ := μ) (x := 0) hw hD) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro res μ₁ ⟨hfilled, hkept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hread : ∀ i < n, μ₁ (src + i) = key i := by
    intro i hi
    exact (hkept _ (by omega)).trans (hkeys i hi)
  have hzero : ∀ r < p, μ₁ (dst + r) = 0 := by
    intro r hr
    exact (hfilled r (by simpa using hr)).trans (List.getElem_replicate ..)
  apply Ends.pieceLast (count_ends key (by simp) (by simp) (by simp)
    hw hS hD hsep hread hkeyLt hzero)
  · intro σ' hpost
    exact ⟨hpost.1, fun a ha => (hpost.2 a ha).trans (hkept a ha)⟩

end ThreeSum.LightHistogram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


