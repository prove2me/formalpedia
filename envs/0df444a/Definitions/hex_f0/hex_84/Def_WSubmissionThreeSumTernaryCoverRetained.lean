-- Prove2me | Definitions.hex_f0.hex_84.Def_WSubmissionThreeSumTernaryCoverRetained
-- name    : WSubmissionThreeSumTernaryCoverRetained
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:39:04.616498+00:00
-- url     : https://prove2.me/theorems/f0849c7e-66d2-570e-a4ed-ee4282d41ff6
-- title:
--   W module Submission.ThreeSum.TernaryCoverRetained
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact endpoint trimming and occurrence multiplicity

Retained graph edges inject into their two actual source buckets.  The
schedule occurrence is retained as part of every representation, so repeated
maps contribute separately.  These bounds do not assert a moment estimate.
-/

namespace ThreeSum.TernaryCoverRetained

open Finset
open scoped BigOperators

variable {E A B K : Type*} [Fintype E]
variable [DecidableEq A] [DecidableEq B] [DecidableEq K]

def bucket (vertices : Finset A) (hash : A → K) (a : K) : Finset A :=
  vertices.filter fun v => hash v = a

def hits (left : E → A) (right : E → B) (hashL : A → K) (hashR : B → K)
    (a b : K) : Finset E :=
  univ.filter fun e => hashL (left e) = a ∧ hashR (right e) = b

/-- Inject actual edges into the product of the two actual endpoint buckets. -/
theorem hits_card_le (left : E → A) (right : E → B)
    (hashL : A → K) (hashR : B → K) (VL : Finset A) (VR : Finset B)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hleft : ∀ e, left e ∈ VL) (hright : ∀ e, right e ∈ VR) (a b : K) :
    (hits left right hashL hashR a b).card ≤
      (bucket VL hashL a).card * (bucket VR hashR b).card := by
  classical
  have hcount : (hits left right hashL hashR a b).card ≤
      (bucket VL hashL a ×ˢ bucket VR hashR b).card := by
    apply card_le_card_of_injOn (fun e => (left e, right e))
    · intro e he
      obtain ⟨hl, hr⟩ := (mem_filter.mp he).2
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨hleft e, hl⟩, mem_filter.mpr ⟨hright e, hr⟩⟩
    · intro e _ f _ h
      exact hinj h
  simpa only [card_product] using hcount

theorem hits_card_le_sq (left : E → A) (right : E → B)
    (hashL : A → K) (hashR : B → K) (VL : Finset A) (VR : Finset B)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hleft : ∀ e, left e ∈ VL) (hright : ∀ e, right e ∈ VR)
    (a b : K) (cap : ℕ)
    (hl : (bucket VL hashL a).card ≤ cap)
    (hr : (bucket VR hashR b).card ≤ cap) :
    (hits left right hashL hashR a b).card ≤ cap ^ 2 := by
  calc
    _ ≤ (bucket VL hashL a).card * (bucket VR hashR b).card :=
      hits_card_le left right hashL hashR VL VR hinj hleft hright a b
    _ ≤ cap * cap := Nat.mul_le_mul hl hr
    _ = cap ^ 2 := by rw [pow_two]

/-- A finite schedule sums occurrence fibers, including repeated maps. -/
theorem occurrence_card_le {C I : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq C] (s : Finset C) (occurrence : C → I) (cap : ℕ)
    (hcap : ∀ i : I, (s.filter fun c => occurrence c = i).card ≤ cap) :
    s.card ≤ Fintype.card I * cap := by
  classical
  calc
    s.card = ∑ i : I, (s.filter fun c => occurrence c = i).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _i : I, cap := sum_le_sum (fun i _ => hcap i)
    _ = Fintype.card I * cap := by simp

end ThreeSum.TernaryCoverRetained
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


