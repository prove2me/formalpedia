-- Prove2me | Definitions.hex_43.hex_c9.Def_WSubmissionThreeSumLightRawAKeys
-- name    : WSubmissionThreeSumLightRawAKeys
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:41:23.382266+00:00
-- url     : https://prove2.me/theorems/43c9c938-f6b6-5f76-980b-0876ad330dc7
-- title:
--   W module Submission.ThreeSum.LightRawAKeys
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_67.hex_a4.Def_WSubmissionThreeSumLightResidues
import Definitions.hex_fc.hex_46.Def_WSubmissionThreeSumLightReportingAffine
import Definitions.hex_3b.hex_b6.Def_WSubmissionThreeSumRawAKeyLists
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual construction of the three lifted original A-key arrays

The middle row is computed by the checked signed remainder routine. Two
affine scans append the minus and plus lifts. Every original position is
retained in each row, and the resulting segment is the exact guarded-key
list whose balancing bound is proved in `RawAKeyLists`.
-/

namespace ThreeSum.LightRawAKeys

open Light LightResidues RawIncidences RawAKeyLists

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

/-- Original array, length, modulus, and first free address. -/
def body (pResidues pAffine : ℕ) : Stmt :=
  .set 4 (v 3 +' k 3 *' v 1) ;;
  .call pResidues [v 0,v 3 +' v 1,v 1,v 2,v 4,k 1] 5 ;;
  .call pAffine [v 3 +' v 1,v 3,v 1,k 0 -' v 2,k 1] 5 ;;
  .call pAffine [v 3 +' v 1,v 3 +' k 2 *' v 1,v 1,v 2,k 1] 5 ;;
  .set 0 (v 3)

def time (n U : ℕ) : ℕ := residuesTime n U+2*LightReportingAffine.time n+150
def space (free n U : ℕ) : ℕ := free+3*n+Nat.log 2 (U+1)+2
def word (p U : ℕ) : ℕ := 4*U+4*p+16

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pResidues pAffine pEmod src free p U : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]? = some (body pResidues pAffine))
    (hres : P[pResidues]? = some (residuesBody pEmod))
    (haff : P[pAffine]? = some LightReportingAffine.body)
    (hem : P[pEmod]? = some emodBody) (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (hsrc : src+xs.length ≤ free)
    (hspace : space free xs.length U ≤ lim.space)
    (hword : (word p U : ℤ) ≤ lim.word) (hd : d+2 ≤ lim.depth)
    (hread : Seg μ src xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,xs.length,p,free] μ (time xs.length U)
      (fun r ν => r=(free : ℤ) ∧ Seg ν free (keys p xs) ∧ Kept μ ν free) := by
  let n := xs.length
  let work := free+3*n
  have hs : free+3*n+Nat.log 2 (U+1)+2 ≤ lim.space := hspace
  have hew : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    simpa only [word,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hword
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hpw : 2*(p : ℤ) ≤ lim.word := by omega
  have horiginal (i : ℕ) (hi : i < n) : μ (src+i)=xs.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hread i hi
  have hremNonneg (i : ℕ) : (0 : ℤ) ≤ xs.getD i 0%(p : ℤ) :=
    Int.emod_nonneg _ hpz.ne'
  have hremLt (i : ℕ) : xs.getD i 0%(p : ℤ) < (p : ℤ) :=
    Int.emod_lt_of_pos _ hpz
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (work : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work,n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [work,n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, work,n,LightReportingAffine.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hr := residues_meets (d := d+1) (μ := μ) (src := src) (dst := free+n)
    (work := work) (n := n) (p := p) (U := U) (c := 1) hres hem hw (by omega) hp
    (by dsimp [work]; omega) (by dsimp [work]; omega) (by dsimp [work]; omega)
    (by left; omega) (by norm_num) hew
    (fun i hi => by rw [horiginal i hi,List.getD_eq_getElem _ _ hi]; exact hvalues _ (List.getElem_mem hi))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hr) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, n,LightReportingAffine.time] <;> omega)
    on_goal -1 => (rintro vr μ₁ ⟨hresValues,hkeep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hmid (i : ℕ) (hi : i < n) : μ₁ (free+n+i)=xs.getD i 0%(p : ℤ) := by
    rw [hresValues i hi,residue_cast hp,one_mul,horiginal i hi]
  have hl := LightReportingAffine.meets (d := d+1) (μ := μ₁) (src := free+n) (dst := free)
    (n := n) (b := -(p : ℤ)) (c := 1) haff hw (by omega) (by omega)
    (by right; right; omega)
    (fun i hi => by rw [one_mul,hmid i hi,abs_of_nonneg (hremNonneg i)]; have hh := hremLt i; omega)
    (fun i hi => by rw [one_mul,hmid i hi]; apply abs_le.mpr; have h0 := hremNonneg i; have h1 := hremLt i; constructor <;> omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hl) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, n,LightReportingAffine.time] <;> omega)
    on_goal -1 => (rintro vl μ₂ ⟨hleft,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hmid₂ (i : ℕ) (hi : i < n) : μ₂ (free+n+i)=xs.getD i 0%(p : ℤ) := by
    rw [hkeep₂ _ (Or.inr (by omega)),hmid i hi]
  have hr := LightReportingAffine.meets (d := d+1) (μ := μ₂) (src := free+n) (dst := free+2*n)
    (n := n) (b := (p : ℤ)) (c := 1) haff hw (by omega) (by omega)
    (by right; left; omega)
    (fun i hi => by rw [one_mul,hmid₂ i hi,abs_of_nonneg (hremNonneg i)]; have hh := hremLt i; omega)
    (fun i hi => by rw [one_mul,hmid₂ i hi]; apply abs_le.mpr; have h0 := hremNonneg i; have h1 := hremLt i; constructor <;> omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hr) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, n,LightReportingAffine.time] <;> omega)
    on_goal -1 => (rintro vp μ₃ ⟨hright,hkeep₃⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (free : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [n,LightReportingAffine.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, n,LightReportingAffine.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,?_⟩
  · rw [keys_eq_liftRows]
    apply LocalKeyArraySemantics.seg_flatMap_rows _ _ n free
      (fun j hj => by simp only [List.length_map]; rfl)
    intro j hj i hi
    have hj3 : j < 3 := by simpa only [List.length_finRange] using hj
    rw [List.getElem_map]
    have hget : xs[i]=xs.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    have hcases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero]
      change μ₃ (free+i)=xs[i]%(p : ℤ)+lift (0 : Fin 3)*(p : ℤ)
      rw [hget,show lift (0 : Fin 3) = -1 from rfl,neg_one_mul]
      rw [hkeep₃ _ (Or.inl (by omega)),hleft i hi,one_mul,hmid i hi]
      omega
    · simp only [Nat.one_mul]
      change μ₃ (free+n+i)=xs[i]%(p : ℤ)+lift (1 : Fin 3)*(p : ℤ)
      rw [hget,show lift (1 : Fin 3) = 0 from rfl,zero_mul,add_zero]
      rw [hkeep₃ _ (Or.inl (by omega)),hmid₂ i hi]
    · change μ₃ (free+2*n+i)=xs[i]%(p : ℤ)+lift (2 : Fin 3)*(p : ℤ)
      rw [hget,show lift (2 : Fin 3) = 1 from rfl,one_mul,hright i hi,one_mul,hmid₂ i hi]
      omega
  · intro a ha
    change μ₃ a=μ a
    rw [hkeep₃ _ (Or.inl (by omega)),hkeep₂ _ (Or.inl ha),
      hkeep₁ _ ⟨by dsimp [work]; omega,Or.inl (by omega)⟩]

def program : Program := [body 1 2,residuesBody 3,LightReportingAffine.body,emodBody]

theorem program_meets {src free p U : ℕ} {μ : ℕ → ℤ} (xs : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 0 < p)
    (hsrc : src+xs.length ≤ free)
    (hspace : space free xs.length U ≤ lim.space)
    (hword : (word p U : ℤ) ≤ lim.word) (hd : d+2 ≤ lim.depth)
    (hread : Seg μ src xs) (hvalues : ∀ x ∈ xs, |x| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,xs.length,p,free] μ (time xs.length U)
      (fun r ν => r=(free : ℤ) ∧ Seg ν free (keys p xs) ∧ Kept μ ν free) :=
  meets rfl rfl rfl rfl xs hw hp hsrc hspace hword hd hread hvalues

theorem time_bound (n U : ℕ) : time n U ≤ 220*(n+1)*(Nat.log 2 (U+1)+1) := by
  unfold time residuesTime residueBudget LightReportingAffine.time
  nlinarith

end ThreeSum.LightRawAKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


