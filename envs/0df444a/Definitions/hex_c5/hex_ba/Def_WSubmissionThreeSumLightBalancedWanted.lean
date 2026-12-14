-- Prove2me | Definitions.hex_c5.hex_ba.Def_WSubmissionThreeSumLightBalancedWanted
-- name    : WSubmissionThreeSumLightBalancedWanted
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:41:36.173661+00:00
-- url     : https://prove2.me/theorems/c5bae78f-5cf7-5983-84d2-72189e535407
-- title:
--   W module Submission.ThreeSum.LightBalancedWanted
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_58.hex_e0.Def_WSubmissionThreeSumLightWantedSetup
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Executable balancing followed by the complete wanted-pair join

The host chooses the common shift from the two original signed arrays and
then builds every matching original-position pair. The returned count obeys
the exact incidence mean bound. The offset and the residue/bucket inputs are
computed by the closed program, with the same duplicate multiplicities.
-/

namespace ThreeSum.LightBalancedWanted

open Light WantedResidueKeys

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Two original signed arrays, their lengths, modulus, and free address. -/
def body (pOffset pWanted : ℕ) : Stmt :=
  .set 6 (v 2 +' v 3) ;;
  .call pOffset [v 0,v 1,v 2,v 3,v 4,v 6,v 5] 7 ;;
  .call pWanted [v 0,v 1,v 2,v 3,v 4,v 7,v 5] 0

def program : Program := ReportingHostRelocation.program
  LightOriginalOffset.program LightWantedSetup.program ++ [body 0 24]

theorem program_length : program.length=26 := rfl

def time (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) : ℕ :=
  LightOriginalOffset.time M NL NR U+
    LightWantedSetup.time M left right NL NR U M
      (LightOriginalOffset.selected M left right NL NR)+100

def space (free M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) : ℕ :=
  max (LightOriginalOffset.space free M (NL+NR) U)
    (LightWantedSetup.space free M left right NL NR U M
      (LightOriginalOffset.selected M left right NL NR))

def word (M NL NR U : ℕ) : ℕ :=
  max (LightOriginalOffset.word M (NL+NR) U) (LightSourceResidues.word M M U M)

variable {lim : Limits}

theorem program_meets {μ : ℕ → ℤ} {a b NL NR M free U d : ℕ} [NeZero M]
    (left right : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+NL ≤ free) (hb : b+NR ≤ free)
    (hspace : space free M left right NL NR U ≤ lim.space)
    (hword : (word M NL NR U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 M+NL+6 ≤ lim.depth)
    (hleft : ∀ i < NL, μ (a+i)=left i) (hright : ∀ j < NR, μ (b+j)=right j)
    (hvaluesL : ∀ i < NL, |left i| ≤ (U : ℤ))
    (hvaluesR : ∀ j < NR, |right j| ≤ (U : ℤ)) :
    Meets lim program 25 d [a,b,NL,NR,M,free] μ (time M left right NL NR U)
      (fun r ν => r=(free : ℤ) ∧
        LightWantedSetup.Output ν free M left right NL NR
          (LightOriginalOffset.selected M left right NL NR) ∧
        M*(ν free).toNat ≤ NL*NR ∧ Kept μ ν free) := by
  let shift := LightOriginalOffset.selected M left right NL NR
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hshift : shift < M := LightOriginalOffset.selected_lt ..
  have hshiftAbs : |(shift : ℤ)| ≤ (M : ℤ) := by
    rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr (by omega)
  have hoffSpace : LightOriginalOffset.space free M (NL+NR) U ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hwantedSpace : LightWantedSetup.space free M left right NL NR U M shift ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hoffWord : (LightOriginalOffset.word M (NL+NR) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwantedWord : (LightSourceResidues.word M M U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hNWord : ((NL+NR : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightOriginalOffset.space at hoffSpace; omega)).trans hw
  have hselected : LightOriginalOffset.selected M (fun i => μ (a+i)) (fun j => μ (b+j)) NL NR=shift :=
    selected_congr hleft hright
  apply Meets.of_body (p := 25) (by rfl : program[25]? = some (body 0 24))
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (NL+NR : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have ho := ((LightOriginalOffset.program_meets (d := d+1) (μ := μ)
    (a := a) (b := b) (nLeft := NL) (nRight := NR) (p := M) (N := NL+NR)
    (free := free) (U := U) hw ha hb (by omega) (by omega) hoffSpace hoffWord (by omega)
    (fun i hi => by rw [hleft i hi]; exact hvaluesL i hi)
    (fun j hj => by rw [hright j hj]; exact hvaluesR j hj)).append
      (LightWantedSetup.program.map (ReportingHostRelocation.relocate 13))).append [body 0 24]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (ho) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro chosen μ₁ ⟨hchosen,hkeepO⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hchosenShift : chosen=(shift : ℤ) := hchosen.trans (congrArg Nat.cast hselected)
  have hs := (ReportingHostRelocation.meets
    (LightWantedSetup.program_meets (d := d+1) (μ := μ₁) (a := a) (b := b)
      (NL := NL) (NR := NR) (M := M) (free := free) (U := U) (D := M) (shift := shift)
      left right hw hM ha hb hwantedSpace hwantedWord hshiftAbs (by omega)
      (fun i hi => (hkeepO _ (by omega)).trans (hleft i hi))
      (fun j hj => (hkeepO _ (by omega)).trans (hright j hj)) hvaluesL hvaluesR)
    LightOriginalOffset.program).append [body 0 24]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hs) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hchosenShift,shift] <;> first | omega | (ring_nf; omega)) | omega | (simp [hchosenShift,shift] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hchosenShift,shift] <;> omega)
    on_goal -1 => (rintro result ν ⟨hresult,houtput,hkeepS⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,houtput,?_,?_⟩
  · change M*(ν free).toNat ≤ NL*NR
    rw [houtput.1,Int.toNat_natCast]
    exact selected_total_bound M left right NL NR
  · intro i hi
    exact (hkeepS i hi).trans (hkeepO i hi)

theorem total_le_div (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR : ℕ) :
    total M left right NL NR (LightOriginalOffset.selected M left right NL NR) ≤ NL*NR/M := by
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne M))).mpr
  simpa only [Nat.mul_comm] using selected_total_bound M left right NL NR

theorem time_bound (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) :
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+NL*NR/M+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by
  have hh := LightWantedSetup.time_bound M left right NL NR U M
    (LightOriginalOffset.selected M left right NL NR)
  have hc := total_le_div M left right NL NR
  calc
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+total M left right NL NR (LightOriginalOffset.selected M left right NL NR)+1)*
        (Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by unfold time; omega
    _ ≤ _ := by gcongr

end ThreeSum.LightBalancedWanted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


