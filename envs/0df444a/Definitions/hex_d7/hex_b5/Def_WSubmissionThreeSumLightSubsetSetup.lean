-- Prove2me | Definitions.hex_d7.hex_b5.Def_WSubmissionThreeSumLightSubsetSetup
-- name    : WSubmissionThreeSumLightSubsetSetup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:32:50.078479+00:00
-- url     : https://prove2.me/theorems/d7b5d35e-170f-5c43-af4e-c8c219c10c10
-- title:
--   W module Submission.ThreeSum.LightSubsetSetup
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A complete subset-rank program, including table construction

This fixed program constructs both lookup tables in scratch and then ranks
one valid mask. Its cost is quadratic in the bit width. The faster cached
rank contract remains available separately, but no supplied table correctness
assumption appears in the fixed-program result below.
-/

namespace ThreeSum.LightSubsetSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: bit width, cardinality, mask, scratch base. -/
def body (pBuild pPowers pRank : ℕ) : Stmt :=
  .set 4 (v 3 +' (v 0 +' k 1) *' (v 0 +' k 1)) ;;
  .call pBuild [v 3,v 0] 5 ;;
  .call pPowers [v 4,v 0 +' k 1,k 2] 5 ;;
  .call pRank [v 0,v 1,v 2,v 0,v 3,v 4] 0

def time (L : ℕ) : ℕ := buildTime L + powTableTime (L+1) + rankTime L + 60

structure Procs (P : Program) (pMain pBuild pFill pRow pLinear pPowers pRank : ℕ) : Prop where
  main : P[pMain]? = some (body pBuild pPowers pRank)
  build : P[pBuild]? = some (buildBody pFill pRow)
  fill : P[pFill]? = some fillBody
  row : P[pRow]? = some (rowBody pLinear)
  linear : P[pLinear]? = some LightArray.linearBody
  powers : P[pPowers]? = some powTableBody
  rank : P[pRank]? = some (rankBody pRank)

theorem meets {pMain pBuild pFill pRow pLinear pPowers pRank : ℕ}
    (C : Procs P pMain pBuild pFill pRow pLinear pPowers pRank)
    {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+3 ≤ lim.depth) :
    Meets lim P pMain d [L,k,m,work] μ (time L)
      (fun r μ' => r = (layerRank L k m : ℤ) ∧ Table μ' work L ∧
        Powers μ' (work+tableSize L) L ∧ Kept μ μ' work) := by
  have hsize : L+1 ≤ tableSize L := by unfold tableSize; nlinarith
  have hcastSize : ((L : ℤ)+1)*((L : ℤ)+1) = (tableSize L : ℤ) := by
    simp [tableSize, pow_two]
  apply Meets.of_body C.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (work+tableSize L : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hbuild := build_meets (d := d+1) (μ := μ) (dst := work) (L := L)
    C.build C.fill C.row C.linear hw (by omega) (by omega) hword
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hbuild _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hbuild) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    on_goal -1 => (rintro _ μ₁ ⟨htable,hkept₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powTable_meets (d := d+1) (μ := μ₁) (dst := work+tableSize L)
    (L := L+1) (b := 2) C.powers hw hspace (by
      intro j hj
      have hb : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      have hbZ : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
      exact hbZ.trans hword)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hpowers _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hpowers) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    on_goal -1 => (rintro _ μ₂ ⟨hpSeg,hkept₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have htable₂ : Table μ₂ work L := by
    intro i hi j hj
    have hb := cell_offset_lt hi hj
    rw [hkept₂ _ (by omega)]
    exact htable i hi j hj
  have hpowSpec := powers_of_segment hpSeg
  have hrank := rank_meets C.rank μ₂ hw (by omega) hspace hword htable₂ hpowSpec
    L k m le_rfl hm (d+1) (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrank _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrank) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
    on_goal -1 => (rintro res μ₃ ⟨hres,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  refine ⟨by simpa using hres, htable₂, hpowSpec, ?_⟩
  intro a ha
  exact (hkept₂ a (by omega)).trans (hkept₁ a (by omega))

def program : Program :=
  [body 1 5 6, buildBody 2 3, fillBody, rowBody 4,
    LightArray.linearBody, powTableBody, rankBody 6]

theorem program_procs : Procs program 0 1 2 3 4 5 6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+3 ≤ lim.depth) :
    Meets lim program 0 d [L,k,m,work] μ (time L)
      (fun r μ' => r = (layerRank L k m : ℤ) ∧ Table μ' work L ∧
        Powers μ' (work+tableSize L) L ∧ Kept μ μ' work) :=
  meets program_procs hw hspace hword hm hd

theorem time_bound (L : ℕ) : time L ≤ 1200*(L+1)^2 := by
  have hb := buildTime_bound L
  unfold time powTableTime rankTime
  nlinarith

end ThreeSum.LightSubsetSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


