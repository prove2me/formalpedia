-- Prove2me | Definitions.hex_1e.hex_60.Def_WSubmissionThreeSumLightBalancedOffset
-- name    : WSubmissionThreeSumLightBalancedOffset
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:33:41.772886+00:00
-- url     : https://prove2.me/theorems/1e608c64-7f05-5232-8bd0-1a1a9f06bcb9
-- title:
--   W module Submission.ThreeSum.LightBalancedOffset
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1a.hex_05.Def_WSubmissionThreeSumLightCyclic
import Definitions.hex_2d.hex_73.Def_WSubmissionThreeSumLightMinimum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# An actual minimum scan of the fast cyclic correlation

The returned offset obeys the exact mean bound for the supplied histograms.
The choice is made by a fixed program, not by an existential witness in the
proof. The histograms themselves are the procedure's array inputs.
-/

namespace ThreeSum.LightBalancedOffset

open Light Karatsuba CyclicFold LightKaratsuba Finset
open scoped BigOperators

def offset {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) : ℕ :=
  LightMinimum.least (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) p

theorem offset_lt {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) : offset F H < p :=
  LightMinimum.least_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

theorem offset_balanced {p : ℕ} [NeZero p] (F H : ZMod p → ℕ) :
    p * Balancing.correlation F H (offset F H : ZMod p) ≤
      (∑ z, F z) * (∑ z, H z) := by
  obtain ⟨z, hz⟩ := Balancing.exists_balanced_offset F H
  have hmin := LightMinimum.least_value_le
    (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) p z.val (ZMod.val_lt z)
  have hminNat : Balancing.correlation F H (offset F H : ZMod p) ≤
      Balancing.correlation F H z := by
    simpa only [offset, ZMod.natCast_zmod_val, Nat.cast_le] using hmin
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard] at hz
  exact (Nat.mul_le_mul_left p hminNat).trans hz

def body (pCyclic pMinimum : ℕ) : Stmt :=
  .call pCyclic [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 7 ;;
  .call pMinimum [v 4, v 6] 0

def time (k p : ℕ) : ℕ :=
  LightCyclic.combinedTime k p + LightMinimum.time p + 100

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pCyclic pMinimum pMultiply pHalf pLinear pFill : ℕ}
    (hmain : P[pMain]? = some (body pCyclic pMinimum))
    (hcyclic : P[pCyclic]? = some (LightCyclic.body pMultiply pLinear))
    (hminimum : P[pMinimum]? = some LightMinimum.body)
    (K : LightKaratsuba.Procs P pMultiply pHalf pLinear pFill)
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a+2^k ≤ work) (hbf : b+2^k ≤ work)
    (hpf : prod+2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+3 ≤ lim.depth) :
    Meets lim P pMain d [2^k,a,b,prod,dst,work,p] μ (time k p)
      fun r μ' => r = (offset F H : ℤ) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightCyclic.correlation_meets (d := d+1) hcyclic K F H hw hpn hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword (by omega) _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightCyclic.correlation_meets (d := d+1) hcyclic K F H hw hpn hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword (by omega)) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨hcorr, hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightMinimum.meets (d := d+1) (src := dst) (n := p) hminimum (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) hw hp (by omega) hcorr _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightMinimum.meets (d := d+1) (src := dst) (n := p) hminimum (fun r => (Balancing.correlation F H (r : ZMod p) : ℤ)) hw hp (by omega) hcorr) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro result μ₂ ⟨hresult, hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  exact ⟨by change result = _; exact hresult, hkeep⟩

def program : Program :=
  [body 1 6, LightCyclic.body 2 4, LightKaratsuba.body 2 3 4 5,
    halfBody, LightArray.linearBody, fillBody, LightMinimum.body]

theorem program_meets
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a+2^k ≤ work) (hbf : b+2^k ≤ work)
    (hpf : prod+2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+3 ≤ lim.depth) :
    Meets lim program 0 d [2^k,a,b,prod,dst,work,p] μ (time k p)
      (fun r μ' => r = (offset F H : ℤ) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j)) :=
  meets rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ F H hw hpn
    hAseg hBseg hA hB haf hbf hpf hdf hsep hspace hword hd

theorem time_bound (k p : ℕ) (hp : p ≤ 2^k) :
    time k p ≤ LightKaratsuba.time k + 226*2^k + 226 := by
  unfold time LightCyclic.combinedTime LightMinimum.time LightArray.linearTime
  omega

theorem rounded_time_fifth_power {p : ℕ} (hp : 0 < p) :
    time (Nat.clog 2 p) p ^ 5 ≤ ((2530+2*226)^5*2^8)*p^8 := by
  exact (Nat.pow_le_pow_left (time_bound _ _ (KaratsubaInterface.le_capacity p)) 5).trans
    (KaratsubaInterface.rounded_time_fifth_power hp 226)

end ThreeSum.LightBalancedOffset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


