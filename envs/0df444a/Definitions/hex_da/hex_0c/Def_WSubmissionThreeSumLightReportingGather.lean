-- Prove2me | Definitions.hex_da.hex_0c.Def_WSubmissionThreeSumLightReportingGather
-- name    : WSubmissionThreeSumLightReportingGather
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:33:26.079572+00:00
-- url     : https://prove2.me/theorems/da0c29ce-eb18-5b56-95c9-eb6706e3e1f9
-- title:
--   W module Submission.ThreeSum.LightReportingGather
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5a.hex_d2.Def_WSubmissionThreeSumLightReportingFilter
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual indexed gathering of selected reporting masks

The index array and source array can lie on either side of the destination.
This supports reusable high-address child scratch and low-address frontier
storage without scanning discarded children or overwriting retained input.
-/

namespace ThreeSum.LightReportingGather

open Light

variable {lim : Limits} {P : Program}

def body : Stmt := pass 5 (v 3) (v 2) (M (v 1 +' M (v 0 +' v 5)))
def program : Program := [body]
def time (t : ℕ) : ℕ := 40*t+10

theorem meets {μ : ℕ → ℤ} {p indices src dst t n d : ℕ}
    (hp : P[p]? = some body) (index : ℕ → ℕ) (value : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrc : src+n ≤ lim.space) (hdst : dst+t ≤ lim.space)
    (hsepI : Apart indices t dst t) (hsepS : Apart src n dst t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadS : ∀ i < n, μ (src+i) = value i)
    (hword : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim P p d [indices,src,dst,t,n] μ (time t)
      (fun _ ν => (∀ i < t, ν (dst+i) = value (index i)) ∧ SameOutside μ ν dst t) := by
  refine .of_body hp (Ends.pass (fun i => value (index i))
    (fun i hi => ?_) ⟨fun i hi => wrote_done (f := fun i => value (index i)) hi,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩
    hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hidx := hindex i hi
  have hreadIdx : wrote μ dst (fun i => value (index i)) i (indices+i) = (index i : ℤ) :=
    (wrote_rest (by rcases hsepI with h | h <;> omega)).trans (hreadI i hi)
  have hreadVal : wrote μ dst (fun i => value (index i)) i (src+index i) = value (index i) :=
    (wrote_rest (by rcases hsepS with h | h <;> omega)).trans (hreadS _ hidx)
  have hv := abs_le.mp (hword _ hidx)
  (focus
    try have := Std.space_le (by assumption)
    try have := Std.const_le (by assumption)
    simp [Limits.Addr, abs_le, -abs_mul, hreadIdx,hreadVal] <;> omega)

theorem program_meets {μ : ℕ → ℤ} {indices src dst t n d : ℕ}
    (index : ℕ → ℕ) (value : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hindices : indices+t ≤ lim.space) (hsrc : src+n ≤ lim.space) (hdst : dst+t ≤ lim.space)
    (hsepI : Apart indices t dst t) (hsepS : Apart src n dst t)
    (hindex : ∀ i < t, index i < n)
    (hreadI : ∀ i < t, μ (indices+i) = (index i : ℤ))
    (hreadS : ∀ i < n, μ (src+i) = value i)
    (hword : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim program 0 d [indices,src,dst,t,n] μ (time t)
      (fun _ ν => Seg ν dst (List.ofFn fun i : Fin t => value (index i.val)) ∧
        SameOutside μ ν dst t) := by
  apply (meets rfl index value hw hindices hsrc hdst hsepI hsepS hindex hreadI hreadS hword).mono le_rfl
  rintro r ν ⟨hout,hkeep⟩
  refine ⟨?_,hkeep⟩
  intro i hi
  have hi' : i < t := by simpa only [List.length_ofFn] using hi
  simpa only [List.getElem_ofFn] using hout i hi'

end ThreeSum.LightReportingGather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


