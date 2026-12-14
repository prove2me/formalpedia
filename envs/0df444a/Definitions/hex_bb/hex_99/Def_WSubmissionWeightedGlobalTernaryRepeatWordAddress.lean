-- Prove2me | Definitions.hex_bb.hex_99.Def_WSubmissionWeightedGlobalTernaryRepeatWordAddress
-- name    : WSubmissionWeightedGlobalTernaryRepeatWordAddress
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:47:40.748562+00:00
-- url     : https://prove2.me/theorems/bb99b670-902e-5f38-bf2c-89621d1e8e39
-- title:
--   W module Submission.Weighted.Global.TernaryRepeatWordAddress
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_74.hex_76.Def_WSubmissionThreeSumLightTernaryRepeatWord
import Definitions.hex_f9.hex_33.Def_WSubmissionWeightedGlobalTernaryCanonicalTupleCodes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalRepeatWordAddress
open ThreeSum.LightTernaryRepeatWord
open TernaryJointType
set_option maxHeartbeats 2000000

theorem positional_replicate (q b r : ℕ) :
    Radix.positionalHash (b:ℤ) (fun x : ℕ=>(x:ℤ)) (List.replicate r q)=(value q b r:ℤ) :=by
  induction r with
  | zero=>simp [Radix.positionalHash,value]
  | succ r ih=>simp only [List.replicate_succ,Radix.positionalHash,ih,value,Nat.cast_add,Nat.cast_mul]; ring

theorem positional_constant_replicate {A : Type*} (x : A) (q b : ℤ) (r : ℕ) :
    Radix.positionalHash b (fun _ : A=>q) (List.replicate r x)=
      Radix.positionalHash b (fun y : ℤ=>y) (List.replicate r q) :=by
  induction r with
  | zero=>simp [Radix.positionalHash]
  | succ r ih=>simp only [List.replicate_succ,Radix.positionalHash,ih]

/-- The executed scalar recurrence is exactly the canonical repeated local
word address used by the literal finite source/query model. -/
theorem canonical_address {L : ℕ} (Q : TritWord L) (r : ℕ) :
    value (TernaryCodeSemantics.address Q) (4^L) r=
      TernaryCodeSemantics.address (WeightedGlobalRepeatedWords.canonical (fun _ : Fin r=>Q)) :=by
  have h:=WeightedGlobalCanonicalTupleCodes.canonical_code (fun _ : Unit=>Q) (fun _ : Fin r=>())
  have hp:=positional_replicate (TernaryCodeSemantics.address Q) (4^L) r
  have hm : Radix.positionalHash ((4^L:ℕ):ℤ)
      (fun _ : Unit=>(TernaryCodeSemantics.address Q:ℤ)) (List.ofFn (fun _ : Fin r=>()))=
      Radix.positionalHash ((4^L:ℕ):ℤ) (fun x : ℕ=>(x:ℤ))
        (List.replicate r (TernaryCodeSemantics.address Q)) :=by
    simp only [List.ofFn_const]
    clear h hp
    induction r with
    | zero=>simp [Radix.positionalHash]
    | succ r ih=>simp only [List.replicate_succ,Radix.positionalHash,ih]
  rw [hm,hp] at h
  exact_mod_cast h

end ThreeSum.WeightedGlobalRepeatWordAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


