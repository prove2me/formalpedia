-- Prove2me | Definitions.hex_1f.hex_e4.Def_WSubmissionThreeSumLightHeaderBands
-- name    : WSubmissionThreeSumLightHeaderBands
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:25:15.934435+00:00
-- url     : https://prove2.me/theorems/1fe4fd0e-4f6e-5f11-89cd-6c565de9a91c
-- title:
--   W module Submission.ThreeSum.LightHeaderBands
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_16.hex_57.Def_WSubmissionThreeSumLightSortedBands
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_e4.hex_c5.Def_WSubmissionThreeSumBandEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Running the owner tables directly from constructed class headers

This wrapper reads the three stored distinct-value lengths and band counts.
All six endpoint pointers and all three counts passed to the owner-table
program are therefore obtained by actual RAM expressions.
-/

namespace ThreeSum.LightHeaderBands

open Light ThreeSum.BandEnumeration

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {lim : Limits} {P : Program}

def At (μ : ℕ → ℤ) (header n : ℕ) (A : Family) : Prop :=
  μ header = (n : ℤ) ∧ μ (header+1) = (A.size : ℤ) ∧
    LightBandEnumeration.At μ (header+2) (header+2+n) A

/-- Arguments: three endpoint-header addresses and output address. -/
def body (pEnumerate : ℕ) : Stmt :=
  .call pEnumerate
    [v 0 +' k 2,v 0 +' k 2 +' M (v 0),
      v 1 +' k 2,v 1 +' k 2 +' M (v 1),
      v 2 +' k 2,v 2 +' k 2 +' M (v 2),
      M (v 0 +' k 1),M (v 1 +' k 1),M (v 2 +' k 1),v 3] 0

def time (a b c : ℕ) : ℕ := LightBandEnumeration.time a b c+100

structure Procs (P : Program) (pMain : ℕ) where
  pEnumerate : ℕ
  enumerate : LightBandEnumeration.Procs P pEnumerate
  main : P[pMain]? = some (body pEnumerate)

theorem Procs.meets {pMain a b c nA nB nC dst U d : ℕ} {μ : ℕ → ℤ}
    (R : Procs P pMain) (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+2+nA+A.size ≤ dst) (hb : b+2+nB+B.size ≤ dst)
    (hc : c+2+nC+C.size ≤ dst)
    (hspace : LightBandEnumeration.space dst A.size B.size C.size ≤ lim.space)
    (hword : (LightBandEnumeration.word A.size B.size C.size U : ℤ) ≤ lim.word)
    (hd : d+LightBandEnumeration.width A.size B.size C.size+5 ≤ lim.depth)
    (hA : At μ a nA A) (hB : At μ b nB B) (hC : At μ c nC C)
    (hAU : LightBandEnumeration.Bounded A U) (hBU : LightBandEnumeration.Bounded B U)
    (hCU : LightBandEnumeration.Bounded C U) :
    Meets lim P pMain d [a,b,c,dst] μ (time A.size B.size C.size)
      (fun r μ' => r = (LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        LightBandEnumeration.Tables μ' dst A B C ∧ Kept μ μ' dst) := by
  obtain ⟨han,has,hA⟩ := hA
  obtain ⟨hbn,hbs,hB⟩ := hB
  obtain ⟨hcn,hcs,hC⟩ := hC
  have hspace' : dst+LightBandEnumeration.count A.size B.size C.size+
      LightBandEnumeration.width A.size B.size C.size+1 ≤ lim.space := hspace
  apply Meets.of_body R.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (R.enumerate.meets (d := d+1) A B C hw (by omega) ha (by omega) hb (by omega) hc hspace hword (by omega) hA hB hC hAU hBU hCU _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (R.enumerate.meets (d := d+1) A B C hw (by omega) ha (by omega) hb (by omega) hc hspace hword (by omega) hA hB hC hAU hBU hCU) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, han,has,hbn,hbs,hcn,hcs,LightBandEnumeration.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [han,has,hbn,hbs,hcn,hcs,LightBandEnumeration.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, han,has,hbn,hbs,hcn,hcs,LightBandEnumeration.time] <;> omega)
    on_goal -1 => (rintro result μ' hresult <;> try with_unfolding_none refine Ends.skip ?_))
  exact hresult

def program : Program :=
  [body 1,LightBandEnumeration.body 2 3 4,clog2Body,powTableBody,
    LightBandTable.body 5,LightBandTable.rowBody 6,LightBandLookup.body 7,LightBandLookup.searchBody 7]

def program_procs : Procs program 0 :=
  ⟨1,⟨2,3,4,5,6,7,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem program_meets {a b c nA nB nC dst U d : ℕ} {μ : ℕ → ℤ}
    (A B C : Family) (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+2+nA+A.size ≤ dst) (hb : b+2+nB+B.size ≤ dst)
    (hc : c+2+nC+C.size ≤ dst)
    (hspace : LightBandEnumeration.space dst A.size B.size C.size ≤ lim.space)
    (hword : (LightBandEnumeration.word A.size B.size C.size U : ℤ) ≤ lim.word)
    (hd : d+LightBandEnumeration.width A.size B.size C.size+5 ≤ lim.depth)
    (hA : At μ a nA A) (hB : At μ b nB B) (hC : At μ c nC C)
    (hAU : LightBandEnumeration.Bounded A U) (hBU : LightBandEnumeration.Bounded B U)
    (hCU : LightBandEnumeration.Bounded C U) :
    Meets lim program 0 d [a,b,c,dst] μ (time A.size B.size C.size)
      (fun r μ' => r = (LightBandEnumeration.count A.size B.size C.size : ℤ) ∧
        LightBandEnumeration.Tables μ' dst A B C ∧ Kept μ μ' dst) :=
  program_procs.meets A B C hw ha hb hc hspace hword hd hA hB hC hAU hBU hCU

end ThreeSum.LightHeaderBands
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


