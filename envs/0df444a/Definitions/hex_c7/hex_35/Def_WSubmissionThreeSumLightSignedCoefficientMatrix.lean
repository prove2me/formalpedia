-- Prove2me | Definitions.hex_c7.hex_35.Def_WSubmissionThreeSumLightSignedCoefficientMatrix
-- name    : WSubmissionThreeSumLightSignedCoefficientMatrix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:21:30.507694+00:00
-- url     : https://prove2.me/theorems/c735782c-fa5a-5c0e-b0a3-3414936aa56b
-- title:
--   W module Submission.ThreeSum.LightSignedCoefficientMatrix
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_90.hex_1c.Def_WSubmissionThreeSumLightSignedCoefficientLayout
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightSignedCoefficientMatrix
open Light
set_option maxHeartbeats 3000000

/-- source,destination,row count,raw digit count. -/
def body (pRow : ℕ) : Stmt :=
  .for 4 (v 2) (.call pRow [v 0 +' v 4 *' (v 3 +' k 2),v 1 +' v 4 *' (v 3 +' k 2),v 3] 5)

def time (rows J : ℕ) : ℕ := rows*(LightSignedCoefficientLayout.time J+100)+10

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pRow src dst rows J U : ℕ}
    (hp : P[proc]?=some (body pRow)) (hrow : P[pRow]?=some LightSignedCoefficientLayout.body)
    (μ : ℕ → ℤ) (f : ℕ → ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth < lim.depth)
    (hsrc : src+rows*(J+2) ≤ dst) (hspace : dst+rows*(J+2) ≤ lim.space)
    (hread : ∀ r < rows, ∀ i < J+2, μ (src+r*(J+2)+i)=f r i)
    (hf : ∀ r < rows, ∀ i < J+2, |f r i| ≤ (U : ℤ))
    (hword : (U : ℤ) ≤ lim.word)
    (hrowsWord : (rows : ℤ) ≤ lim.word) (hJWord : ((J+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P proc depth [src,dst,rows,J] μ (time rows J)
      (fun _ ν => (∀ r < rows, ∀ i < J+2,
        ν (dst+r*(J+2)+i)=f r (TernarySignedLayout.offset J i)) ∧
        SameOutside μ ν dst (rows*(J+2))) := by
  apply Meets.of_body hp
  unfold body time
  refine Ends.for (fun r σ => ∃ Z ν,
      σ=⟨frame [src,dst,rows,J,r,Z],ν⟩ ∧
      (∀ s < r, ∀ i < J+2, ν (dst+s*(J+2)+i)=f s (TernarySignedLayout.offset J i)) ∧
      SameOutside μ ν dst (rows*(J+2))) rows
      (LightSignedCoefficientLayout.time J+90) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro s hs; omega
  case round =>
    rintro r _ hr _ ⟨Z,ν,rfl,written,kept⟩
    have hend : r*(J+2)+(J+2) ≤ rows*(J+2) := by
      have hh := Nat.mul_le_mul_right (J+2) (show r+1 ≤ rows by omega)
      nlinarith
    have hoffWord : ((r*(J+2) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show r*(J+2) ≤ lim.space by omega)).trans hw
    have hsrcWord : ((src+r*(J+2) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show src+r*(J+2) ≤ lim.space by omega)).trans hw
    have hdstWord : ((dst+r*(J+2) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show dst+r*(J+2) ≤ lim.space by omega)).trans hw
    have hoffWordInt : (r : ℤ)*((J : ℤ)+2) ≤ lim.word := by exact_mod_cast hoffWord
    have hoffNonnegInt : 0 ≤ (r : ℤ)*((J : ℤ)+2) := by positivity
    have hsrcWordInt : (src : ℤ)+(r : ℤ)*((J : ℤ)+2) ≤ lim.word := by exact_mod_cast hsrcWord
    have hdstWordInt : (dst : ℤ)+(r : ℤ)*((J : ℤ)+2) ≤ lim.word := by exact_mod_cast hdstWord
    have hreadν (i : ℕ) (hi : i < J+2) : ν (src+r*(J+2)+i)=f r i := by
      rw [kept _ (Or.inl (by omega)),hread r hr i hi]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (LightSignedCoefficientLayout.meets (depth := depth+1) (src := src+r*(J+2)) (dst := dst+r*(J+2)) (J := J) (U := U) hrow ν (f r) hw (by omega) (by omega) hreadν (hf r hr) hword _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightSignedCoefficientLayout.meets (depth := depth+1) (src := src+r*(J+2)) (dst := dst+r*(J+2)) (J := J) (U := U) hrow ν (f r) hw (by omega) (by omega) hreadν (hf r hr) hword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedCoefficientLayout.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSignedCoefficientLayout.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightSignedCoefficientLayout.time] <;> omega)
      on_goal -1 => (rintro R ξ ⟨values,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,R,ξ,by simp [update_frame_setLocal],?_,?_⟩
    · intro s hs i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · have hoff : s*(J+2)+i < r*(J+2) := by
          have hh := Nat.mul_le_mul_right (J+2) (show s+1 ≤ r by omega)
          nlinarith
        rw [hkeep _ (Or.inl (by omega)),written s hs i hi]
      · simpa [Nat.add_assoc] using values i hi
    · intro a ha
      rw [hkeep a (by omega),kept a ha]
  case done => rintro _ _ ⟨Z,ν,rfl,written,kept⟩; exact ⟨written,kept⟩
  case bound => rintro r _ _ _ ⟨Z,ν,rfl,_,_⟩; (focus
                                                try have := Std.space_le (by assumption)
                                                try have := Std.const_le (by assumption)
                                                simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightSignedCoefficientMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


