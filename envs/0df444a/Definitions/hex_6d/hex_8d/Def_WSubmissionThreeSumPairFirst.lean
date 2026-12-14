-- Prove2me | Definitions.hex_6d.hex_8d.Def_WSubmissionThreeSumPairFirst
-- name    : WSubmissionThreeSumPairFirst
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:19:15.73823+00:00
-- url     : https://prove2.me/theorems/6d8d0386-920c-5ee3-9feb-37cf2e705b84
-- title:
--   W module Submission.ThreeSum.PairFirst
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.DivMod
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.LightPairSearch
set_option maxHeartbeats 300000
def first (good : ℕ → Prop) [DecidablePred good] : ℕ → ℕ
  | 0 => 0
  | k+1 => if first good k=0 ∧ good k then k+1 else first good k

theorem first_le (good : ℕ → Prop) [DecidablePred good] : ∀ k, first good k≤k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [first]; split <;> omega

theorem first_spec (good : ℕ → Prop) [DecidablePred good] : ∀ k,
    (first good k=0 ↔ ∀ i<k, ¬good i) ∧
    (∀ s, first good k=s+1 → s<k ∧ good s ∧ ∀ i<s, ¬good i) := by
  intro k
  induction k with
  | zero => simp [first]
  | succ k ih =>
    by_cases hz : first good k=0
    · by_cases hg : good k
      · simp only [first,hz,hg,and_self,ite_true]
        constructor
        · constructor
          · omega
          · intro h; exact False.elim ((h k (by omega)) hg)
        · intro s hs
          have he : s=k := by omega
          subst s
          exact ⟨by omega,hg,ih.1.mp hz⟩
      · simp only [first,hz,hg,and_false,ite_false]
        constructor
        · simp only [true_iff]
          intro i hi
          by_cases hik : i<k
          · exact ih.1.mp hz i hik
          · have he : i=k := by omega
            simpa only [he] using hg
        · intro s hs; omega
    · simp only [first,hz,false_and,ite_false]
      constructor
      · constructor
        · exact fun h => False.elim h
        · intro h; exact False.elim (hz (ih.1.mpr (fun i hi => h i (by omega))))
      · intro s hs
        obtain ⟨hlt,hgood,hmin⟩ := ih.2 s hs
        exact ⟨by omega,hgood,hmin⟩

def goodCode (q : ℕ) (good : ℕ → ℕ → Prop) (k : ℕ) : Prop := good (k/q) (k%q)
instance (q : ℕ) (good : ℕ → ℕ → Prop) [DecidableRel good] : DecidablePred (goodCode q good) :=
  fun k => inferInstanceAs (Decidable (good (k/q) (k%q)))

theorem goodCode_pair (q u v : ℕ) (hq : 0<q) (hv : v<q)
    (good : ℕ → ℕ → Prop) : goodCode q good (u*q+v) ↔ good u v := by
  have hdiv : (u*q+v)/q=u := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hv,Nat.zero_add]
  have hmod : (u*q+v)%q=v := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv]
  simp only [goodCode,hdiv,hmod]


end ThreeSum.LightPairSearch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


