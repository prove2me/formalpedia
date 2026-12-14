-- Prove2me | Definitions.hex_0d.hex_ed.Def_WSubmissionThreeSumLightWantedRow
-- name    : WSubmissionThreeSumLightWantedRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:00:09.428756+00:00
-- url     : https://prove2.me/theorems/0ded1e48-6f32-5a54-86c9-cab79dc47742
-- title:
--   W module Submission.ThreeSum.LightWantedRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Append an entire matching residue fiber as original-position pairs

The row performs exactly one iteration per matching right index. It writes
interleaved original left/right positions and preserves every earlier row.
-/

namespace ThreeSum.LightWantedRow

open Light

set_option maxHeartbeats 900000

/-- Left position, right-index array, fiber start/length, output base,
and number of pairs already written. -/
def body : Stmt :=
  .for 6 (v 3) (
    .store (v 4 +' k 2 *' (v 5 +' v 6)) (v 0) ;;
    .store (v 4 +' k 2 *' (v 5 +' v 6) +' k 1) (M (v 1 +' v 2 +' v 6)))

def time (n : ℕ) : ℕ := 120*n+20

def Inv (μ : ℕ → ℤ) (left src start n dst previous j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ=⟨frame [left,src,start,n,dst,previous,j],ν⟩ ∧
    (∀ t < j, ν (dst+2*(previous+t))=(left : ℤ) ∧
      ν (dst+2*(previous+t)+1)=μ (src+start+t)) ∧
    SameOutside μ ν (dst+2*previous) (2*n)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain left src start n dst previous : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+start+n ≤ dst) (hspace : dst+2*(previous+n) ≤ lim.space)
    (hleft : (left : ℤ) ≤ lim.word)
    (hvalues : ∀ t < n, |μ (src+start+t)| ≤ lim.word) :
    Meets lim P pMain d [left,src,start,n,dst,previous] μ (time n)
      (fun _ ν => (∀ t < n, ν (dst+2*(previous+t))=(left : ℤ) ∧
        ν (dst+2*(previous+t)+1)=μ (src+start+t)) ∧
        SameOutside μ ν (dst+2*previous) (2*n)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ left src start n dst previous) n 112 ?start ?round ?done ?bound
  case start =>
    refine ⟨μ,by simp [update_frame_setLocal],?_,SameOutside.refl⟩
    intro t ht
    omega
  case round =>
    rintro j _ hj _ ⟨ν,rfl,written,kept⟩
    have hread : ν (src+start+j)=μ (src+start+j) := kept _ (Or.inl (by omega))
    have hvalue := abs_le.mp (hvalues j hj)
    have hreadAfter : Function.update ν (dst+2*(previous+j)) (left : ℤ) (src+start+j)=
        μ (src+start+j) := by
      rw [Function.update_of_ne (by omega),hread]
    have haddress : ((src : ℤ)+(start : ℤ)+(j : ℤ)).toNat=src+start+j := by omega
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+2*(previous+j)) (left : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+2*(previous+j)+1) (μ (src+start+j) : ℤ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddress,hreadAfter] <;> first | omega | (ring_nf; omega)) | omega | (simp [haddress,hreadAfter] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, haddress,hreadAfter] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,
      Function.update (Function.update ν (dst+2*(previous+j)) (left : ℤ))
        (dst+2*(previous+j)+1) (μ (src+start+j)),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written t ht).1
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact (written t ht).2
      · constructor
        · rw [Function.update_of_ne (by omega),Function.update_self]
        · rw [Function.update_self]
    · intro a ha
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact kept a ha
  case done =>
    rintro _ _ ⟨ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro j _ hj _ ⟨ν,rfl,_,_⟩
    simp

def program : Program := [body]

end ThreeSum.LightWantedRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


