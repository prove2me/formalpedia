-- Prove2me | Definitions.hex_71.hex_92.Def_WSubmissionThreeSumLightSourceHistogram
-- name    : WSubmissionThreeSumLightSourceHistogram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:52:54.457227+00:00
-- url     : https://prove2.me/theorems/71920ee3-83ce-5790-af73-0a64451fad7f
-- title:
--   W module Submission.ThreeSum.LightSourceHistogram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_26.hex_e9.Def_WSubmissionThreeSumLightSourceResidues
import Definitions.hex_7a.hex_46.Def_WSubmissionThreeSumLightHistogram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact source histogram from original signed inputs

This complete wrapper computes the two-modulus key of every original input,
clears the histogram, and increments it once per input incidence. The carry
offset is supplied as a signed integer. No residue-array or histogram oracle
appears in the input contract.
-/

namespace ThreeSum.LightSourceHistogram

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- Arguments: original source, histogram destination, item count, first
modulus, histogram modulus, key scratch, remainder scratch, carry offset. -/
def body (pKeys pHistogram : ℕ) : Stmt :=
  .call pKeys [v 0,v 5,v 2,v 3,v 4,v 6,v 7] 8 ;;
  .call pHistogram [v 5,v 1,v 2,v 4] 8

def time (n p m U D : ℕ) : ℕ :=
  LightSourceResidues.time n p U D + LightHistogram.histogramTime n m + 40

structure Procs (P : Program) (pMain : ℕ) where
  pKeys : ℕ
  pEmod : ℕ
  pHistogram : ℕ
  pFill : ℕ
  keys : P[pKeys]? = some (LightSourceResidues.body pEmod)
  emod : P[pEmod]? = some emodBody
  histogram : P[pHistogram]? = some (LightHistogram.histogramBody pFill)
  fill : P[pFill]? = some fillBody
  main : P[pMain]? = some (body pKeys pHistogram)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src hist n p m codes work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ codes) (hhist : hist+m ≤ codes) (hcodes : codes+n ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,hist,n,p,m,codes,work,shift] μ (time n p m U D)
      (fun _ ν =>
        (∀ i < n, ν (codes+i) =
          (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r n : ℤ)) ∧
        KeptBut μ ν codes hist m) := by
  have hwork : work ≤ lim.space := by
    unfold LightSourceResidues.space at hspace
    omega
  apply Meets.of_body S.main
  unfold body time
  have hkeys := LightSourceResidues.meets (d := d+1) (μ := μ)
    (src := src) (dst := codes) (n := n) (p := p) (m := m) (work := work)
    (U := U) (D := D) (shift := shift) S.keys S.emod hw hd hp hm
    (by omega) hcodes hspace (Or.inl hsrc) hshift hword hvalues
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hkeys _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hkeys) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> omega)
    on_goal -1 => (rintro r ν₁ ⟨keys,kept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hhistogram := LightHistogram.histogram_meets (d := d+1) (μ := ν₁)
    (src := codes) (dst := hist) (n := n) (p := m) S.histogram S.fill
    (fun i => LightSourceResidues.key p m shift (μ (src+i))) hw hd
    (by omega) (by omega) (Or.inr hhist) keys
    (fun i _ => LightSourceResidues.key_lt hm shift (μ (src+i)))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hhistogram _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hhistogram) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightSourceResidues.time,LightResidues.residueBudget, LightHistogram.histogramTime,LightHistogram.countTime] <;> omega)
    on_goal -1 => (rintro r ν₂ ⟨counts,kept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,counts,?_⟩
  · intro i hi
    exact (kept₂ _ (Or.inr (by omega))).trans (keys i hi)
  · intro a ⟨ha,hout⟩
    exact (kept₂ a hout).trans (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 3,LightSourceResidues.body 2,emodBody,LightHistogram.histogramBody 4,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {src hist n p m codes work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ codes) (hhist : hist+m ≤ codes) (hcodes : codes+n ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,hist,n,p,m,codes,work,shift] μ (time n p m U D)
      (fun _ ν =>
        (∀ i < n, ν (codes+i) =
          (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r n : ℤ)) ∧
        KeptBut μ ν codes hist m) := by
  exact programProcs.meets hw hd hp hm hsrc hhist hcodes hspace hshift hword hvalues

theorem time_bound (n p m U D : ℕ) :
    time n p m U D ≤
      278*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+13*m+63 := by
  have hr := LightSourceResidues.time_bound n p U D
  unfold time LightHistogram.histogramTime LightHistogram.countTime fillTime
  nlinarith

end ThreeSum.LightSourceHistogram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


