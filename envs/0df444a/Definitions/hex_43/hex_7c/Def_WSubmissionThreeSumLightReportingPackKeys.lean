-- Prove2me | Definitions.hex_43.hex_7c.Def_WSubmissionThreeSumLightReportingPackKeys
-- name    : WSubmissionThreeSumLightReportingPackKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:02:22.318959+00:00
-- url     : https://prove2.me/theorems/437cfd87-823e-53b7-a644-3832a3c87995
-- title:
--   W module Submission.ThreeSum.LightReportingPackKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_30.hex_63.Def_WSubmissionThreeSumReportingHostPackedCatalog
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # The actual linear pass that packs prefix keys and original catalog indices -/

namespace ThreeSum.LightReportingPackKeys

open Light LightArray ReportingHostPackedCatalog

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  pass 5 (v 2) (v 4)
    (((M (v 0 +' v 5) +' v 3 *' M (v 1 +' v 5)) *' (v 2 +' k 1)) +' v 5)

def time (n : ℕ) : ℕ := 50*n+10

def word (radix n : ℕ) : ℕ := radix^2*(n+1)+n+radix+2

theorem meets {p inL inR n radix dst : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some body) (left right : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hleft : inL+n ≤ dst) (hright : inR+n ≤ dst) (hdst : dst+n ≤ lim.space)
    (hword : (word radix n : ℤ) ≤ lim.word)
    (hreadL : ∀ i < n, μ (inL+i) = (left i : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (right i : ℤ))
    (hboundL : ∀ i < n, left i < radix) (hboundR : ∀ i < n, right i < radix) :
    Meets lim P p d [inL,inR,n,radix,dst] μ (time n)
      (fun _ μ' => Seg μ' dst (codes (fun i => pairKey radix (left i) (right i)) n) ∧
        SameOutside μ μ' dst n) := by
  have hnWord : ((n+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega : n+1 ≤ word radix n)).trans hword
  have hsepL : SourceSafe inL dst n := Or.inr (Or.inl hleft)
  have hsepR : SourceSafe inR dst n := Or.inr (Or.inl hright)
  refine .of_body hp (Ends.pass
    (fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ))
    (fun i hi => ?_) ⟨?_,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  · have hrL := source_read (μ := μ)
      (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hsepL hi
    have hrR := source_read (μ := μ)
      (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hsepR hi
    have hb := pairKey_lt (hboundL i hi) (hboundR i hi)
    have hf := packed_lt (key := fun j => pairKey radix (left j) (right j)) hi hb
    simp only [packed,pairKey,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hrL hrR
    have hmN : radix*right i ≤ word radix n := by unfold pairKey at hb; unfold word; nlinarith
    have hkN : pairKey radix (left i) (right i) ≤ word radix n := by unfold word; nlinarith
    have hpN : pairKey radix (left i) (right i)*(n+1) ≤ word radix n := by
      simp only [packed] at hf
      unfold word
      omega
    have hfN : packed (fun j => pairKey radix (left j) (right j)) n i ≤ word radix n := by
      unfold word
      omega
    have hmZ : (radix : ℤ)*(right i : ℤ) ≤ lim.word := (by exact_mod_cast hmN :
      (radix : ℤ)*(right i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hkZ : (left i : ℤ)+(radix : ℤ)*(right i : ℤ) ≤ lim.word := (by exact_mod_cast hkN :
      (left i : ℤ)+(radix : ℤ)*(right i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hpZ : ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ lim.word :=
      (by exact_mod_cast hpN :
        ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) ≤ (word radix n : ℤ)).trans hword
    have hfZ : ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1)+(i : ℤ) ≤ lim.word :=
      (by exact_mod_cast hfN :
        ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1)+(i : ℤ) ≤ (word radix n : ℤ)).trans hword
    have hm0 : 0 ≤ (radix : ℤ)*(right i : ℤ) := by positivity
    have hp0 : 0 ≤ ((left i : ℤ)+(radix : ℤ)*(right i : ℤ))*((n : ℤ)+1) := by positivity
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul, hrL,hrR,hreadL i hi,hreadR i hi,packed,pairKey] <;> omega)
  · intro i hi
    have hi' : i < n := by simpa only [codes,List.length_ofFn] using hi
    simpa only [codes,List.getElem_ofFn] using
      (wrote_done (μ := μ) (dst := dst)
        (f := fun i => (packed (fun j => pairKey radix (left j) (right j)) n i : ℤ)) hi')

def program : Program := [body]

theorem program_meets {inL inR n radix dst : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℕ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hleft : inL+n ≤ dst) (hright : inR+n ≤ dst) (hdst : dst+n ≤ lim.space)
    (hword : (word radix n : ℤ) ≤ lim.word)
    (hreadL : ∀ i < n, μ (inL+i) = (left i : ℤ))
    (hreadR : ∀ i < n, μ (inR+i) = (right i : ℤ))
    (hboundL : ∀ i < n, left i < radix) (hboundR : ∀ i < n, right i < radix) :
    Meets lim program 0 d [inL,inR,n,radix,dst] μ (time n)
      (fun _ μ' => Seg μ' dst (codes (fun i => pairKey radix (left i) (right i)) n) ∧
        SameOutside μ μ' dst n) :=
  meets rfl left right hw hleft hright hdst hword hreadL hreadR hboundL hboundR

end ThreeSum.LightReportingPackKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


