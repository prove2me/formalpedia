-- Prove2me | Definitions.hex_f6.hex_7c.Def_ThreeSumFull05fix
-- name    : ThreeSumFull05fix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:22:41.940105+00:00
-- url     : https://prove2.me/theorems/f67c7d64-7a52-5d2e-b6b4-9709bc8cfe2a
-- title:
--   ThreeSumFull05fix
-- statement:
--   ThreeSumFull05fix following staged handoff wave6/threesum/handoffs/threesum/05fix/chunk_05fix.lean. Three-sum full-closure chunk 05fix continuing the ThreeSum assembly; predecessor ThreeSumFull04fix published (job 52a485cf PUBLISHED tid 40df8663). Sandbox-validated under Lean v4.33.1: build_05fix21 RESULT exit=0 wall=35s covering the current sandbox file byte-identical to this staged file.
-- source:
--   Local v4.33.1 port; see wave6/threesum/handoffs/threesum/05fix/chunk_05fix.lean (gate run142).

import Definitions.hex_40.hex_df.Def_ThreeSumFull04fix
import Mathlib
import Mathlib.Data.List.Dedup

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightLocalKeyRow (from Submission/Submission/ThreeSum/LightLocalKeyRow.lean) -/

/-!
# Computing one complete row of signed local output keys

For every stored output mask, this fixed program sums the true and false
coefficients outside that mask and subtracts the two sums. It constructs
its own zero row and powers table. Both input coefficient rows and the
literal output-mask enumeration remain intact.
-/

namespace ThreeSum.LightLocalKeyRow

open Light LightSubsetAddress

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/-- Width, masks, mask count, false coefficients, true coefficients, free. -/
def body (pFill pHashes pLinear : ℕ) : Stmt :=
  (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 5 ) ( v 0))) ) (Stmt.seq (
  .set 7 ((Expr.op Op.add (v 6 ) ( v 2))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 7 ) ( v 2))) ) (Stmt.seq (
  .call pFill [v 5,v 0,k 0] 9 ) (Stmt.seq (
  .call pHashes [v 0,v 1,v 6,v 2,v 4,v 5,v 8] 9 ) (Stmt.seq (
  .call pHashes [v 0,v 1,v 7,v 2,v 3,v 5,v 8] 9 ) (Stmt.seq (
  .call pLinear [v 6,v 7,v 6,v 2,(Expr.op Op.sub (k 0 ) ( k 1))] 9 ) (
  .set 0 (v 6)
))))))))

def time (L n : ℕ) : ℕ := fillTime L+2*LightMaskHashes.time L n+LightArray.linearTime n+300
def space (free L n : ℕ) : ℕ := free+L+2*n+(L+1)
def word (L U : ℕ) : ℕ := 2*LightOneHot.word L U+2

structure Procs (P : Program) (pMain : ℕ) where
  pFill : ℕ
  pHashes : ℕ
  pPowers : ℕ
  pHash : ℕ
  pLinear : ℕ
  main : P[pMain]? = some (body pFill pHashes pLinear)
  fill : P[pFill]? = some fillBody
  hashes : P[pHashes]? = some (LightMaskHashes.body pPowers pHash)
  powers : P[pPowers]? = some powTableBody
  hash : P[pHash]? = some (LightOneHot.body pHash)
  linear : P[pLinear]? = some LightArray.linearBody

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L masks n srcFalse srcTrue free U : ℕ}
    (mask wFalse wTrue : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+2 ≤ lim.depth)
    (hspace : space free L n ≤ lim.space)
    (hmasks : masks+n ≤ free) (hfalse : srcFalse+L ≤ free) (htrue : srcTrue+L ≤ free)
    (hword : (word L U : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hreadFalse : ∀ i < L, μ (srcFalse+i) = (wFalse i : ℤ))
    (hreadTrue : ∀ i < L, μ (srcTrue+i) = (wTrue i : ℤ))
    (hboundFalse : ∀ i < L, wFalse i ≤ U) (hboundTrue : ∀ i < L, wTrue i ≤ U) :
    Meets lim P pMain d [L,masks,n,srcFalse,srcTrue,free] μ (time L n)
      (fun r ν => r=((free+L : ℕ) : ℤ) ∧
        (∀ i < n, ν (free+L+i) =
          (OneHotMask.eval wTrue (fun _ => 0) L (mask i) : ℤ)-
          (OneHotMask.eval wFalse (fun _ => 0) L (mask i) : ℤ)) ∧ Kept μ ν free) := by
  let dst := free+L
  let tmp := dst+n
  let work := tmp+n
  have hs : work+(L+1) ≤ lim.space := by dsimp [work,tmp,dst]; unfold space at hspace; omega
  have hhashWord : (LightOneHot.word L U : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show LightOneHot.word L U ≤ word L U by unfold word; omega)).trans hword
  have hv : 2*((L*U : ℕ) : ℤ) ≤ lim.word := by
    have hu : L*U ≤ LightOneHot.word L U :=
      (Nat.mul_le_mul_right U (Nat.le_succ L)).trans (Nat.le_add_left _ _)
    have hn : 2*(L*U) ≤ word L U :=
      (Nat.mul_le_mul_left 2 hu).trans (Nat.le_add_right _ _)
    exact (by exact_mod_cast hn : 2*((L*U : ℕ) : ℤ) ≤ (word L U : ℤ)).trans hword
  have hzero : ∀ i < L, (0 : ℕ) ≤ U := by simp
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (tmp : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hf := fill_meets (d := d+1) (μ := μ) (dst := free) (n := L) (x := 0) S.fill hw (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hf _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hf ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro r₁ μ₁ ⟨hfilled,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hz₁ (i : ℕ) (hi : i < L) : μ₁ (free+i)=(0 : ℤ) := by
    exact (hfilled i (by simpa using hi)).trans (List.getElem_replicate ..)
  have hm₁ (i : ℕ) (hi : i < n) : μ₁ (masks+i)=(mask i : ℤ) :=
    (hkeep₁ _ (Or.inl (by omega))).trans (hmaskRead i hi)
  have ht₁ (i : ℕ) (hi : i < L) : μ₁ (srcTrue+i)=(wTrue i : ℤ) :=
    (hkeep₁ _ (Or.inl (by omega))).trans (hreadTrue i hi)
  have hfirst := LightMaskHashes.meets (d := d+1) (μ := μ₁) (L := L) (masks := masks)
    (dst := dst) (n := n) (src0 := srcTrue) (src1 := free) (work := work) (U := U)
    S.hashes S.powers S.hash mask wTrue (fun _ => 0) hw (by omega) hs
    (by dsimp [dst]; omega) (by dsimp [dst]; omega) le_rfl (by dsimp [work,tmp]; omega)
    hhashWord hm₁ hmaskLt ht₁ hz₁ hboundTrue hzero
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hfirst _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hfirst ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro r₂ μ₂ ⟨hvaluesTrue,hpow₂,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hm₂ (i : ℕ) (hi : i < n) : μ₂ (masks+i)=(mask i : ℤ) :=
    (hkeep₂ _ ⟨by dsimp [work,tmp,dst]; omega,Or.inl (by dsimp [dst]; omega)⟩).trans (hm₁ i hi)
  have hf₂ (i : ℕ) (hi : i < L) : μ₂ (srcFalse+i)=(wFalse i : ℤ) := by
    rw [hkeep₂ _ ⟨by dsimp [work,tmp,dst]; omega,Or.inl (by dsimp [dst]; omega)⟩,
      hkeep₁ _ (Or.inl (by omega))]
    exact hreadFalse i hi
  have hz₂ (i : ℕ) (hi : i < L) : μ₂ (free+i)=(0 : ℤ) :=
    (hkeep₂ _ ⟨by dsimp [work,tmp,dst]; omega,Or.inl (by dsimp [dst]; omega)⟩).trans (hz₁ i hi)
  have hsecond := LightMaskHashes.meets (d := d+1) (μ := μ₂) (L := L) (masks := masks)
    (dst := tmp) (n := n) (src0 := srcFalse) (src1 := free) (work := work) (U := U)
    S.hashes S.powers S.hash mask wFalse (fun _ => 0) hw (by omega) hs
    (by dsimp [tmp,dst]; omega) (by dsimp [tmp,dst]; omega)
    (by dsimp [tmp,dst]; omega) le_rfl hhashWord hm₂ hmaskLt hf₂ hz₂ hboundFalse hzero
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsecond _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsecond ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro r₃ μ₃ ⟨hvaluesFalse,hpow₃,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have ht₃ (i : ℕ) (hi : i < n) :
      μ₃ (dst+i)=(OneHotMask.eval wTrue (fun _ => 0) L (mask i) : ℤ) :=
    (hkeep₃ _ ⟨by dsimp [work,tmp]; omega,Or.inl (by dsimp [tmp]; omega)⟩).trans (hvaluesTrue i hi)
  have hvalues : ∀ i < n, |μ₃ (dst+i)| ≤ ((L*U : ℕ) : ℤ) ∧
      |μ₃ (tmp+i)| ≤ ((L*U : ℕ) : ℤ) := by
    intro i hi
    rw [ht₃ i hi,hvaluesFalse i hi]
    simp only [Int.abs_natCast]
    exact ⟨Int.ofNat_le.mpr (OneHotMask.eval_le hboundTrue hzero),
      Int.ofNat_le.mpr (OneHotMask.eval_le hboundFalse hzero)⟩
  have hl := LightArray.linear_bounded_meets (d := d+1) (μ := μ₃)
    (srcA := dst) (srcB := tmp) (dst := dst) (n := n) (U := L*U) (c := -1)
    S.linear hw (by omega) (by omega) (by omega) (Or.inl rfl)
    (Or.inr (Or.inr (by dsimp [tmp]; omega))) (by norm_num) hv hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro r₄ μ₄ ⟨hout,hkeep₄⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp [dst],?_,?_⟩
  · intro i hi
    change μ₄ (dst+i)=_
    rw [hout i hi,ht₃ i hi,hvaluesFalse i hi]
    ring
  · intro a ha
    change μ₄ a=μ a
    rw [hkeep₄ _ (Or.inl (by dsimp [dst]; omega)),
      hkeep₃ _ ⟨by dsimp [work,tmp,dst]; omega,Or.inl (by dsimp [tmp,dst]; omega)⟩,
      hkeep₂ _ ⟨by dsimp [work,tmp,dst]; omega,Or.inl (by dsimp [dst]; omega)⟩,
      hkeep₁ _ (Or.inl ha)]

def program : Program := [body 1 2 5,fillBody,LightMaskHashes.body 3 4,
  powTableBody,LightOneHot.body 4,LightArray.linearBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem time_bound (L n : ℕ) : time L n ≤ 950*(L+1)*(n+1) := by
  have h := LightMaskHashes.time_bound L n
  unfold time fillTime LightArray.linearTime
  nlinarith

end ThreeSum.LightLocalKeyRow
end

section
/-! unit: Submission.ThreeSum.LightLocalKeys (from Submission/Submission/ThreeSum/LightLocalKeys.lean) -/

/-!
# Complete occurrence-by-output local key array

The loop reads the two stored coefficient rows for each schedule occurrence,
constructs every signed local output key, and copies that row into the final
contiguous array. It reuses the row scratch and preserves earlier rows.
-/

namespace ThreeSum.LightLocalKeys

open Light

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

/-- Width, masks, masks per row, packed coefficient rows, occurrences, output, free. -/
def body (pRow pCopy : ℕ) : Stmt :=
  .for 7 (v 4) (
    (Stmt.seq (
    .call pRow [v 0,v 1,v 2,(Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 7 ) ( ((Expr.op Op.mul (k 2 ) ( v 0))))))),
      (Expr.op Op.add (Expr.op Op.add (
      v 3 ) ( (Expr.op Op.mul (v 7 ) ( ((Expr.op Op.mul (k 2 ) ( v 0))))) )) ( v 0)),v 6] 8 ) (
    .call pCopy [v 8,(Expr.op Op.add (v 5 ) ( (Expr.op Op.mul (v 7 ) ( v 2)))),v 2] 9)))

def time (L n rows : ℕ) : ℕ := rows*(LightLocalKeyRow.time L n+copyTime n+130)+20
def word (L U rows : ℕ) : ℕ := LightLocalKeyRow.word L U+rows+2*L+1

def Inv (μ : ℕ → ℤ) (L masks n maps rows dst free : ℕ)
    (mask : ℕ → ℕ) (wFalse wTrue : ℕ → ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r s : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [L,masks,n,maps,rows,dst,free,j,r,s],ν⟩ ∧
    (∀ k < j, ∀ i < n, ν (dst+k*n+i)=
      (OneHotMask.eval (wTrue k) (fun _ => 0) L (mask i) : ℤ)-
      (OneHotMask.eval (wFalse k) (fun _ => 0) L (mask i) : ℤ)) ∧ Kept μ ν dst

structure Procs (P : Program) (pMain : ℕ) where
  pRow : ℕ
  pCopy : ℕ
  main : P[pMain]? = some (body pRow pCopy)
  row : LightLocalKeyRow.Procs P pRow
  copy : P[pCopy]? = some copyBody

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L masks n maps rows dst free U : ℕ}
    (mask : ℕ → ℕ) (wFalse wTrue : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+3 ≤ lim.depth)
    (hspace : LightLocalKeyRow.space free L n ≤ lim.space)
    (hmasks : masks+n ≤ dst) (hmaps : maps+rows*(2*L) ≤ dst) (hdst : dst+rows*n ≤ free)
    (hword : (word L U rows : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i)=(mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hreadFalse : ∀ j < rows, ∀ i < L, μ (maps+j*(2*L)+i)=(wFalse j i : ℤ))
    (hreadTrue : ∀ j < rows, ∀ i < L, μ (maps+j*(2*L)+L+i)=(wTrue j i : ℤ))
    (hboundFalse : ∀ j < rows, ∀ i < L, wFalse j i ≤ U)
    (hboundTrue : ∀ j < rows, ∀ i < L, wTrue j i ≤ U) :
    Meets lim P pMain d [L,masks,n,maps,rows,dst,free] μ (time L n rows)
      (fun _ ν =>
        (∀ j < rows, ∀ i < n, ν (dst+j*n+i)=
          (OneHotMask.eval (wTrue j) (fun _ => 0) L (mask i) : ℤ)-
          (OneHotMask.eval (wFalse j) (fun _ => 0) L (mask i) : ℤ)) ∧ Kept μ ν dst) := by
  have hs : free+L+2*n+(L+1) ≤ lim.space := hspace
  have hrowWord : (LightLocalKeyRow.word L U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show LightLocalKeyRow.word L U ≤ word L U rows by unfold word; omega)).trans hword
  have hrowsWord : (rows : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show rows ≤ word L U rows by unfold word; omega)).trans hword
  have hwidthWord : (2 : ℤ)*L ≤ lim.word := by
    have hh : 2*L ≤ word L U rows := by unfold word; omega
    exact (by exact_mod_cast hh : (2 : ℤ)*L ≤ (word L U rows : ℤ)).trans hword
  have htwoWord : (2 : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show 2 ≤ LightLocalKeyRow.word L U by
      unfold LightLocalKeyRow.word; omega)).trans hrowWord
  apply Meets.of_body S.main
  unfold body time
  refine Ends.for (Inv μ L masks n maps rows dst free mask wFalse wTrue) rows
    (LightLocalKeyRow.time L n+copyTime n+120) ?_ ?_ ?_ ?_
  · refine ⟨0,0,μ,?_,?_,by intro a ha; rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 2).symm)
    · intro j hj; omega
  · rintro j _ hj _ ⟨r,s,ν,rfl,written,kept⟩
    have hmj := Nat.mul_le_mul_right (2*L) (show j+1 ≤ rows by omega)
    have hdj := Nat.mul_le_mul_right n (show j+1 ≤ rows by omega)
    simp only [Nat.add_mul,one_mul] at hmj hdj
    have hmProd : (j : ℤ)*(2*L : ℤ) ≤ lim.word := by
      have hh : j*(2*L) ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (j : ℤ)*(2*L : ℤ) ≤ lim.space).trans hw
    have hmNonnegative : (0 : ℤ) ≤ (j : ℤ)*(2*(L : ℤ)) := by positivity
    have hmAddr : (maps : ℤ)+(j : ℤ)*(2*L : ℤ)+L ≤ lim.word := by
      have hh : maps+j*(2*L)+L ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (maps : ℤ)+(j : ℤ)*(2*L : ℤ)+L ≤ lim.space).trans hw
    have hdProd : (j : ℤ)*n ≤ lim.word := by
      have hh : j*n ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (j : ℤ)*n ≤ lim.space).trans hw
    have hdAddr : (dst : ℤ)+(j : ℤ)*n ≤ lim.word := by
      have hh : dst+j*n ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (dst : ℤ)+(j : ℤ)*n ≤ lim.space).trans hw
    have hmRead (i : ℕ) (hi : i < n) : ν (masks+i)=(mask i : ℤ) :=
      (kept _ (by omega)).trans (hmaskRead i hi)
    have hfRead (i : ℕ) (hi : i < L) : ν (maps+j*(2*L)+i)=(wFalse j i : ℤ) :=
      (kept _ (by omega)).trans (hreadFalse j hj i hi)
    have htRead (i : ℕ) (hi : i < L) : ν (maps+j*(2*L)+L+i)=(wTrue j i : ℤ) :=
      (kept _ (by omega)).trans (hreadTrue j hj i hi)
    have hr := S.row.meets (d := d+1) (μ := ν) (L := L) (masks := masks) (n := n)
      (srcFalse := maps+j*(2*L)) (srcTrue := maps+j*(2*L)+L) (free := free) (U := U)
      mask (wFalse j) (wTrue j) hw (by omega) hspace (by omega) (by omega) (by omega)
      hrowWord hmRead hmaskLt hfRead htRead (hboundFalse j hj) (hboundTrue j hj)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro row μ₁ ⟨hrowPtr,hrow,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hc := copy_meets (d := d+1) (μ := μ₁) (src := free+L)
      (dst := dst+j*n) (n := n) S.copy hw (by omega) (by omega) (Or.inr (by omega))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrowPtr, LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrowPtr, LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrowPtr, LightLocalKeyRow.time, LightMaskHashes.time, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro copied μ₂ ⟨hcopy,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,row,copied,μ₂,by simp [update_frame_setLocal],?_,?_⟩
    · intro k hk i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hki := Nat.mul_le_mul_right n (show k+1 ≤ j by omega)
        simp only [Nat.add_mul,one_mul] at hki
        rw [hkeep₂ _ (Or.inl (by omega)),hkeep₁ _ (by omega)]
        exact written k hk i hi
      · rw [hcopy i hi,hrow i hi]
    · intro a ha
      rw [hkeep₂ _ (Or.inl (by omega)),hkeep₁ _ (by omega)]
      exact kept a ha
  · rintro _ _ ⟨r,s,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro j _ hj _ ⟨r,s,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1 7,LightLocalKeyRow.body 2 3 6,fillBody,
  LightMaskHashes.body 4 5,powTableBody,LightOneHot.body 5,
  LightArray.linearBody,copyBody]

def programProcs : Procs program 0 :=
  ⟨1,7,rfl,⟨2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem time_bound (L n rows : ℕ) : time L n rows ≤ 1200*(L+1)*(n+1)*(rows+1) := by
  have hh := LightLocalKeyRow.time_bound L n
  have hper : LightLocalKeyRow.time L n+copyTime n+130 ≤ 1100*(L+1)*(n+1) := by
    unfold copyTime
    nlinarith
  have hm := Nat.mul_le_mul_left rows hper
  have he : 1200*(L+1)*(n+1)*(rows+1) = rows*(1100*(L+1)*(n+1))+20+
      (100*rows*(L+1)*(n+1)+1200*L*n+1200*L+1200*n+1180) := by ring
  unfold time
  rw [he]
  omega

end ThreeSum.LightLocalKeys
end

section
/-! unit: Submission.ThreeSum.LocalKeyArraySemantics (from Submission/Submission/ThreeSum/LocalKeyArraySemantics.lean) -/

/-!
# Exact local-output array semantics

The physical occurrence-major rows are the same list of original records
used by the verified global radix product constructor.
-/

namespace ThreeSum.LocalKeyArraySemantics

open GlobalEncoding GlobalKeyEnumeration LocalHashMoments LocalCoverBounds
open Light

set_option maxHeartbeats 1800000

theorem seg_flatMap_rows {α : Type*} {μ : ℕ → ℤ} (xs : List α)
    (f : α → List ℤ) (n dst : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length=n)
    (hread : ∀ (j : ℕ) (hj : j < xs.length) (i : ℕ) (hi : i < n),
      μ (dst+j*n+i)=(f xs[j])[i]'(by rw [hlen _ (List.getElem_mem hj)]; exact hi)) :
    Seg μ dst (xs.flatMap f) := by
  induction xs generalizing dst with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply seg_append.mpr
    constructor
    · intro i hi
      have hin : i < n := by rw [hlen x (by simp)] at hi; exact hi
      have hh := hread 0 (by simp) i hin
      change μ (dst+0*n+i)=(f x)[i] at hh
      simpa only [Nat.zero_mul,Nat.add_zero] using hh
    · rw [hlen x (by simp)]
      apply ih (dst+n) (fun a ha => hlen a (by simp [ha]))
      intro j hj i hi
      have hh := hread (j+1) (by simpa using hj) i hi
      simpa only [List.getElem_cons_succ,show dst+(j+1)*n+i=dst+n+j*n+i by ring] using hh

theorem localKeys_eq_flatMap (h : ℕ) :
    localKeys h = (List.finRange (scheduleSize h)).flatMap
      (fun o => List.ofFn (fun i => blockKey (o,layerRecord h i))) := by
  simp only [localKeys,localRecords,List.product,List.map_flatMap,List.map_map,
    layers,List.map_ofFn,Function.comp_def]

theorem seg_localKeys {h dst : ℕ} {μ : ℕ → ℤ}
    (hout : ∀ j < scheduleSize h, ∀ i < outputCount (512*h) h,
      μ (dst+j*outputCount (512*h) h+i)=
        (OneHotMask.eval (BlockCoefficientRows.mapRow h true j) (fun _ => 0) (512*h)
          (LocalMaskGraph.maskAt (512*h) (2*h) i) : ℤ)-
        (OneHotMask.eval (BlockCoefficientRows.mapRow h false j) (fun _ => 0) (512*h)
          (LocalMaskGraph.maskAt (512*h) (2*h) i) : ℤ)) :
    Seg μ dst (localKeys h) := by
  rw [localKeys_eq_flatMap]
  apply seg_flatMap_rows _ _ (outputCount (512*h) h) dst (by simp [outputCount])
  intro j hj i hi
  have hj' : j < scheduleSize h := by simpa only [List.length_finRange] using hj
  rw [hout j hj' i hi]
  have he := OutputKeyMasks.indexed_blockKey ⟨j,hj'⟩ ⟨i,hi⟩
  have ho : (List.finRange (scheduleSize h))[j]=⟨j,hj'⟩ := by
    apply Fin.ext
    simp
  simpa only [List.getElem_ofFn,ho] using he

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_original {pMain h masks maps dst free : ℕ} {μ : ℕ → ℤ}
    (S : LightLocalKeys.Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+3 ≤ lim.depth)
    (hspace : LightLocalKeyRow.space free (512*h) (outputCount (512*h) h) ≤ lim.space)
    (hmasks : masks+outputCount (512*h) h ≤ dst)
    (hmaps : maps+scheduleSize h*(2*(512*h)) ≤ dst)
    (hdst : dst+scheduleSize h*outputCount (512*h) h ≤ free)
    (hword : (LightLocalKeys.word (512*h) (localPrime h) (scheduleSize h) : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < outputCount (512*h) h,
      μ (masks+i)=(LocalMaskGraph.maskAt (512*h) (2*h) i : ℤ))
    (hreadFalse : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+i)=(BlockCoefficientRows.mapRow h false j i : ℤ))
    (hreadTrue : ∀ j < scheduleSize h, ∀ i < 512*h,
      μ (maps+j*(2*(512*h))+512*h+i)=(BlockCoefficientRows.mapRow h true j i : ℤ)) :
    Meets lim P pMain d [512*h,masks,outputCount (512*h) h,maps,scheduleSize h,dst,free] μ
      (LightLocalKeys.time (512*h) (outputCount (512*h) h) (scheduleSize h))
      (fun _ ν => Seg ν dst (localKeys h) ∧ Kept μ ν dst) := by
  apply (S.meets (U := localPrime h) (LocalMaskGraph.maskAt (512*h) (2*h))
    (BlockCoefficientRows.mapRow h false) (BlockCoefficientRows.mapRow h true)
    hw hd hspace hmasks hmaps hdst hword hmaskRead
    (fun i hi => (LocalMaskGraph.maskAt_spec hi).1) hreadFalse hreadTrue
    (fun j hj i hi => BlockCoefficientRows.mapRow_le false hj hi)
    (fun j hj i hi => BlockCoefficientRows.mapRow_le true hj hi)).mono le_rfl
  intro r ν ⟨hout,hkeep⟩
  exact ⟨seg_localKeys hout,hkeep⟩

end ThreeSum.LocalKeyArraySemantics
end

section
/-! unit: Submission.ThreeSum.BandCandidateRowsMemory (from Submission/Submission/ThreeSum/BandCandidateRowsMemory.lean) -/

/-! # List and memory interfaces for the exact candidate record array -/

namespace ThreeSum.BandCandidateRows

open Light BandEnumeration

set_option maxHeartbeats 1300000

theorem mem_records_owner {A B C : Family} {r : Record} (hr : r ∈ records A B C) :
    ∃ o : Owner A B C, fromOwner A B C o=r := by
  rcases List.mem_append.mp hr with hb | hh
  · obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hk
    exact ⟨.inl (⟨j,List.mem_range.mp hj⟩,⟨k,List.mem_range.mp hk⟩),he⟩
  · rcases List.mem_append.mp hh with hb | hc
    · obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hj
      exact ⟨.inr (⟨i,List.mem_range.mp hi⟩,.inl ⟨j,List.mem_range.mp hj⟩),he⟩
    · obtain ⟨i,hi,hk⟩ := List.mem_flatMap.mp hc
      obtain ⟨k,hk,he⟩ := List.mem_map.mp hk
      exact ⟨.inr (⟨i,List.mem_range.mp hi⟩,.inr ⟨k,List.mem_range.mp hk⟩),he⟩

theorem records_sound {A B C : Family} {r : Record}
    (hr : r ∈ records A B C) (hf : r.flag=1) :
    r.a < A.size ∧ r.b < B.size ∧ r.c < C.size ∧
      Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (r.a,r.b,r.c) := by
  obtain ⟨o,rfl⟩ := mem_records_owner hr
  exact fromOwner_sound A B C o hf

theorem records_flag {A B C : Family} {r : Record} (hr : r ∈ records A B C) :
    r.flag=0 ∨ r.flag=1 := by
  obtain ⟨o,rfl⟩ := mem_records_owner hr
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩ <;> exact make_flag _ _ _ _

theorem getD_sound {A B C : Family} {s : ℕ} (hs : s < (records A B C).length)
    (hf : ((records A B C).getD s default).flag=1) :
    let r := (records A B C).getD s default
    r.a < A.size ∧ r.b < B.size ∧ r.c < C.size ∧
      Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (r.a,r.b,r.c) := by
  apply records_sound _ hf
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem seg_record {μ : ℕ → ℤ} {dst s : ℕ} {rs : List Record}
    (H : Seg μ dst (cells rs)) (hs : s < rs.length) :
    Seg μ (dst+4*s) (rs.getD s default).cells:= by
  intro j hj
  have hj4 : j < 4 := by simpa [Record.cells] using hj
  have hi : s*4+j < (cells rs).length := by rw [cells_length]; omega
  have he := H.getD hi 0
  rw [cells,OutputDecodeOrder.getD_flatMap_uniform rs Record.cells 4
    (by intro r _; rfl) default 0 hs hj4,List.getD_eq_getElem _ _ hj] at he
  simpa only [Nat.mul_comm s 4,Nat.add_assoc] using he

theorem seg_cells {μ : ℕ → ℤ} {dst : ℕ} (rs : List Record)
    (H : ∀ s < rs.length, Seg μ (dst+4*s) (rs.getD s default).cells) :
    Seg μ dst (cells rs) := by
  apply LocalKeyArraySemantics.seg_flatMap_rows rs Record.cells 4 dst (by intro r _; rfl)
  intro s hs j hj
  have hrec := H s hs
  rw [List.getD_eq_getElem _ _ hs] at hrec
  have he := hrec j (by simpa [Record.cells] using hj)
  simpa only [Nat.mul_comm s 4,Nat.add_assoc] using he

theorem seg_rect {μ : ℕ → ℤ} {dst m n : ℕ} (F : ℕ → ℕ → Record)
    (H : ∀ i < m, ∀ j < n, Seg μ (dst+4*(i*n+j)) (F i j).cells) :
    Seg μ dst (cells (rect m n F)) := by
  apply seg_cells
  intro s hs
  have hs' : s < m*n := by rwa [rect_length] at hs
  have hn : 0 < n := by
    by_contra h
    have hn : n=0 := by omega
    simp [hn] at hs'
  have hi : s/n < m := (Nat.div_lt_iff_lt_mul hn).mpr hs'
  have hj : s%n < n := Nat.mod_lt s hn
  have hindex : s/n*n+s%n=s := by simpa only [Nat.mul_comm] using Nat.div_add_mod s n
  have he := H (s/n) hi (s%n) hj
  have hr := rect_getD F hi hj
  rw [hindex] at he hr
  rwa [hr]

theorem record_fields {μ : ℕ → ℤ} {dst : ℕ} {r : Record}
    (H : Seg μ dst r.cells) :
    μ dst=(r.flag : ℤ) ∧ μ (dst+1)=(r.a : ℤ) ∧
      μ (dst+2)=(r.b : ℤ) ∧ μ (dst+3)=(r.c : ℤ) := by
  simpa [Record.cells,seg_cons,Nat.add_assoc] using H

end ThreeSum.BandCandidateRows
end

section
/-! unit: Submission.ThreeSum.BandPartition (from Submission/Submission/ThreeSum/BandPartition.lean) -/

/-!
# Consecutive bands of a strictly increasing array

The last band is truncated. Every input position belongs to its quotient
band, the bands are strictly separated, and each band has at most `g` entries.
The quotient in these specifications is realized by `LightBandPartition`.
-/

namespace ThreeSum.BandPartition

def size (n g : ℕ) : ℕ := if n = 0 then 0 else (n-1)/g+1
def start (g i : ℕ) : ℕ := i*g
def stop (n g i : ℕ) : ℕ := min n ((i+1)*g)

theorem size_le (n g : ℕ) : size n g ≤ n := by
  unfold size
  split_ifs with h
  · omega
  · have hdiv := Nat.div_le_self (n-1) g
    omega

theorem size_mono {n m g : ℕ} (h : n ≤ m) : size n g ≤ size m g := by
  by_cases hn : n = 0
  · simp [size,hn]
  · have hm : m ≠ 0 := by omega
    have hd := Nat.div_le_div_right (c := g) (show n-1 ≤ m-1 by omega)
    simp only [size,if_neg hn,if_neg hm]
    omega

/-- A finite ceiling bound, including the empty input. -/
theorem size_mul_le (n g : ℕ) : size n g*g ≤ n+g := by
  by_cases hn : n = 0
  · simp [size,hn]
  · have hd := Nat.div_mul_le_self (n-1) g
    simp only [size,if_neg hn,Nat.add_mul,Nat.one_mul]
    omega

theorem start_lt {n g i : ℕ} (hg : 0 < g) (hi : i < size n g) : start g i < n := by
  unfold size at hi
  split_ifs at hi with hn
  · omega
  · have hid : i ≤ (n-1)/g := by omega
    have hm := (Nat.le_div_iff_mul_le hg).mp hid
    unfold start
    omega

theorem start_lt_stop {n g i : ℕ} (hg : 0 < g) (hi : i < size n g) :
    start g i < stop n g i := by
  have hn := start_lt hg hi
  unfold start stop at *
  have hprod : i*g < (i+1)*g := Nat.mul_lt_mul_of_pos_right (by omega) hg
  omega

theorem stop_le (n g i : ℕ) : stop n g i ≤ n := min_le_left _ _

theorem stop_sub_one_lt {n g i : ℕ} (hg : 0 < g) (hi : i < size n g) :
    stop n g i-1 < n := by
  have hp := start_lt_stop hg hi
  have hs := stop_le n g i
  omega

theorem length_le (n g i : ℕ) : stop n g i-start g i ≤ g := by
  have hle : stop n g i ≤ (i+1)*g := min_le_right _ _
  unfold start
  simp only [Nat.add_mul,Nat.one_mul] at hle
  omega

theorem index_lt_size {n g i : ℕ} (hi : i < n) : i/g < size n g := by
  have hn : n ≠ 0 := by omega
  have hh := Nat.div_le_div_right (c := g) (show i ≤ n-1 by omega)
  simp only [size,if_neg hn]
  omega

theorem index_bounds {n g i : ℕ} (hg : 0 < g) (hi : i < n) :
    start g (i/g) ≤ i ∧ i < stop n g (i/g) := by
  have hlo := Nat.div_mul_le_self i g
  have hmod := Nat.mod_lt i hg
  have hsum := Nat.mod_add_div i g
  unfold start stop
  constructor
  · exact hlo
  · have hh : i < (i/g+1)*g := by nlinarith
    omega

theorem monotone_of_strict {f : ℕ → ℤ} {n i j : ℕ}
    (hs : ∀ i j, i < j → j < n → f i < f j) (hij : i ≤ j) (hj : j < n) :
    f i ≤ f j := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (hs i j h hj).le
  · rfl

def family (f : ℕ → ℤ) (n g : ℕ) (hg : 0 < g)
    (hs : ∀ i j, i < j → j < n → f i < f j) : BandEnumeration.Family where
  size := size n g
  lower i := f (start g i)
  upper i := f (stop n g i-1)
  nonempty i hi := monotone_of_strict hs (by have := start_lt_stop hg hi; omega)
    (stop_sub_one_lt hg hi)
  sorted i j hij hj := monotone_of_strict hs (Nat.mul_le_mul_right g hij) (start_lt hg hj)
  separated i j hij hj := by
    have hstop : stop n g i ≤ (i+1)*g := min_le_right _ _
    have hprod : (i+1)*g ≤ j*g := Nat.mul_le_mul_right g (by omega)
    have hpositive : 0 < j*g := by
      have hjpos : 0 < j := by omega
      exact Nat.mul_pos hjpos hg
    apply hs _ _ (by unfold start; omega) (start_lt hg hj)

theorem covers (f : ℕ → ℤ) (n g : ℕ) (hg : 0 < g)
    (hs : ∀ i j, i < j → j < n → f i < f j) {i : ℕ} (hi : i < n) :
    let A := family f n g hg hs
    A.lower (i/g) ≤ f i ∧ f i ≤ A.upper (i/g) := by
  have hb := index_bounds hg hi
  have hib := index_lt_size (g := g) hi
  exact ⟨monotone_of_strict hs hb.1 hi,
    monotone_of_strict hs (by omega) (stop_sub_one_lt hg hib)⟩

end ThreeSum.BandPartition
end

section
/-! unit: Submission.ThreeSumApsp.Lang.Lib.Merge (from Submission/Submission/ThreeSumApsp/Lang/Lib/Merge.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Merging two segments

merge(a, na, b, nb, dst) writes the merge of the na cells from a and the nb cells from b to the na +
nb cells from dst, within `mergeTime (na + nb)` steps (`merge_meets`).  The model is `List.merge`:
the next output is the head of the first list unless the head of the second list is smaller.
Nothing is assumed about the order of the two lists.  Numbers are only compared and copied, so their
size does not matter.
-/


namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Merge

/-! ## The pure side: one step of List.merge on the rests of two lists -/

variable {l r : List ℤ} {i j : ℕ}

theorem step_left (hi : i < l.length) (hj : j < r.length) (h : l[i] ≤ r[j]) :
    (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons]
  simp [h]

theorem step_right (hi : i < l.length) (hj : j < r.length) (h : r[j] < l[i]) :
    (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons]
  simp [not_le.2 h]

theorem step_left_end (hi : i < l.length) (hj : r.length ≤ j) :
    (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) := by
  rw [List.drop_eq_nil_of_le hj, List.merge_right, List.merge_right, List.drop_eq_getElem_cons hi]

theorem step_right_end (hi : l.length ≤ i) (hj : j < r.length) :
    (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1)) := by
  rw [List.drop_eq_nil_of_le hi, List.nil_merge, List.nil_merge, List.drop_eq_getElem_cons hj]

end Merge

/-! ## The program -/

namespace Merge

/-- The local variables of merge: the arguments a, na, b, nb, dst, and the numbers i and j of cells
already taken from the first and the second list. -/
abbrev ListA : ℕ := 0
@[inherit_doc ListA] abbrev LenA : ℕ := 1
@[inherit_doc ListA] abbrev ListB : ℕ := 2
@[inherit_doc ListA] abbrev LenB : ℕ := 3
@[inherit_doc ListA] abbrev Dest : ℕ := 4
@[inherit_doc ListA] abbrev DoneA : ℕ := 5
@[inherit_doc ListA] abbrev DoneB : ℕ := 6

end Merge

open Merge in
/-- The next output is the head of the first list: dst[i + j] := a[i]; i := i + 1. -/
def mergeTakeLeft : Stmt :=
  (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v Dest ) ( v DoneA )) ( v DoneB))) (M ((Expr.op Op.add (v ListA ) ( v DoneA)))) ) (
  .set DoneA ((Expr.op Op.add (v DoneA ) ( k 1)))
))

open Merge in
/-- The next output is the head of the second list: dst[i + j] := b[j]; j := j + 1. -/
def mergeTakeRight : Stmt :=
  (Stmt.seq (
  .store ((Expr.op Op.add (Expr.op Op.add (v Dest ) ( v DoneA )) ( v DoneB))) (M ((Expr.op Op.add (v ListB ) ( v DoneB)))) ) (
  .set DoneB ((Expr.op Op.add (v DoneB ) ( k 1)))
))

open Merge in
/-- merge(a, na, b, nb, dst). -/
def mergeBody : Stmt :=
  (Stmt.seq (
  .set DoneA (k 0) ) (Stmt.seq (
  .set DoneB (k 0) ) (
  .while ((Cond.lt ((Expr.op Op.add (v DoneA ) ( v DoneB)) ) ( (Expr.op Op.add (v LenA ) ( v LenB))))) (
    .ite ((Cond.lt (v DoneA ) ( v LenA)))
      (.ite ((Cond.lt (v DoneB ) ( v LenB)))
        (.ite ((Cond.lt (M ((Expr.op Op.add (v ListB ) ( v DoneB))) ) ( M ((Expr.op Op.add (v ListA ) ( v DoneA)))))) mergeTakeRight mergeTakeLeft)
        mergeTakeLeft)
      mergeTakeRight)
)))

namespace Merge

/-- What merge assumes: the two lists lie in the memory, and the output region is within the memory
and meets neither of them. -/
structure Pre (lim : Limits) (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  segL : Seg μ a l
  segR : Seg μ b r
  spaceL : a + l.length ≤ lim.space
  spaceR : b + r.length ≤ lim.space
  spaceD : dst + (l.length + r.length) ≤ lim.space
  sepL : Apart a l.length dst (l.length + r.length)
  sepR : Apart b r.length dst (l.length + r.length)

/-- The state after i cells of the first list and j cells of the second have been taken: they stand,
merged, in the first i + j cells of dst, and no cell outside dst has changed. -/
def Inv (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (i j : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (out : List ℤ), σ = ⟨frame [a, l.length, b, r.length, dst, i, j], μ'⟩ ∧
    i ≤ l.length ∧ j ≤ r.length ∧ SameOutside μ μ' dst (l.length + r.length) ∧
    out.length = i + j ∧ Seg μ' dst out ∧ out ++ (l.drop i).merge (r.drop j) = l.merge r

/-- The invariant of the loop: t cells have been taken. -/
def Taken (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ i j, i + j = t ∧ Inv μ a b dst l r i j σ

variable {μ : ℕ → ℤ} {a b dst : ℕ} {l r : List ℤ} {i j : ℕ}

/-- dst[i + j] := a[i]; i := i + 1. -/
theorem takeLeft (C : Pre lim μ a b dst l r) {σ : State} (h : Inv μ a b dst l r i j σ)
    (hi : i < l.length)
    (hm : (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j)) :
    mergeTakeLeft.Runs lim σ (Taken μ a b dst l r (i + j + 1)) := by
  obtain ⟨μ', out, rfl, -, hj, same, hlen, seg, hout⟩ := h
  (obtain ⟨⟩ := id C; )
  have hread : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get hi)
  have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
  refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, mergeTakeLeft] <;> omega), i + 1, j, by omega,
    Function.update μ' (dst + out.length) l[i], out ++ [l[i]], ?_, hi, hj,
    same.update ⟨by omega, by omega⟩ _,
    by simp only [List.length_append, List.length_singleton]; omega,
    seg.snoc _, by rw [← hout, hm]; simp⟩
  simp [mergeTakeLeft, update_frame_setLocal, haddr, hread]

/-- dst[i + j] := b[j]; j := j + 1. -/
theorem takeRight (C : Pre lim μ a b dst l r) {σ : State} (h : Inv μ a b dst l r i j σ)
    (hj : j < r.length)
    (hm : (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1))) :
    mergeTakeRight.Runs lim σ (Taken μ a b dst l r (i + j + 1)) := by
  obtain ⟨μ', out, rfl, hi, -, same, hlen, seg, hout⟩ := h
  (obtain ⟨⟩ := id C; )
  have hread : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get hj)
  have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
  refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, mergeTakeRight] <;> omega), i, j + 1, by omega,
    Function.update μ' (dst + out.length) r[j], out ++ [r[j]], ?_, hi, hj,
    same.update ⟨by omega, by omega⟩ _,
    by simp only [List.length_append, List.length_singleton]; omega,
    seg.snoc _, by rw [← hout, hm]; simp⟩
  simp [mergeTakeRight, update_frame_setLocal, haddr, hread]

/-- The time of merge, for n = na + nb numbers. -/
@[simp] def _root_.Light.mergeTime (n : ℕ) : ℕ := 40 * n + 12

/-- **merge(a, na, b, nb, dst)** writes `List.merge` of the two lists to dst and changes nothing
else. -/
theorem _root_.Light.merge_meets {p : ℕ} (hp : P[p]? = some mergeBody)
    (C : Pre lim μ a b dst l r) :
    Meets lim P p d [a, l.length, b, r.length, dst] μ (mergeTime (l.length + r.length)) fun _ μ' =>
      Seg μ' dst (l.merge r) ∧ SameOutside μ μ' dst (l.length + r.length) := by
  (obtain ⟨⟩ := id C; )
  refine .of_body hp ?_
  unfold mergeTime
  -- i := 0; j := 0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- while i + j < na + nb
  refine Ends.whileBlock (Taken μ a b dst l r) (l.length + r.length) ?start ?round ?done
    (by simp [mergeTakeLeft, mergeTakeRight]; omega)
  case start =>
    exact ⟨0, 0, rfl, μ, [], rfl, Nat.zero_le _, Nat.zero_le _, .refl, rfl, Seg.nil, by simp⟩
  case done =>
    rintro _ ⟨i, j, hij, μ', out, rfl, hi, hj, same, hlen, seg, hout⟩
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at hout
    exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp; omega, by simpa [← hout] using seg, same⟩
  case round =>
    rintro _ σ ht ⟨i, j, rfl, hI⟩
    have left := takeLeft C hI
    have right := takeRight C hI
    obtain ⟨μ', out, rfl, hi, hj, same, -⟩ := hI
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp; omega, ?_⟩
    -- The next output is the head of the first list unless the head of the second list is smaller.
    by_cases c1 : i < l.length
    · refine .ite_pos ?_
      by_cases c2 : j < r.length
      · have hreadL : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get c1)
        have hreadR : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get c2)
        refine .ite_pos ?_
        by_cases c3 : r[j] < l[i]
        · exact .ite_pos (right c2 (step_right c1 c2 c3)) (by simpa [hreadL, hreadR] using c3)
        · exact .ite_neg (left c1 (step_left c1 c2 (not_lt.1 c3)))
            (by simpa [hreadL, hreadR] using c3)
      · exact .ite_neg (left c1 (step_left_end c1 (by omega)))
    · exact .ite_neg (right (by omega) (step_right_end (by omega) (by omega)))

end Merge

end Light
end

section
/-! unit: Submission.ThreeSumApsp.Lang.Lib.MergeSort (from Submission/Submission/ThreeSumApsp/Lang/Lib/MergeSort.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Merge sort

sort(n, a, fr) sorts the n cells from a in place, in ascending order (`sort_meets`).  It is the
recursive merge sort: sort the first ⌈n/2⌉ cells, sort the rest, merge the two halves into the n
cells from the free pointer fr, and copy them back.  It calls half, merge and copy.

The proof is an induction on n.  `body_ends` treats the body of the procedure, given that the
procedure sorts the lists of half the length, and `join_ends` its last two calls; `sorted_merge`
says that what the four calls leave is a sorted permutation of the list.  The number of steps,
`sortTime n`, is of the order n log n (`clog_split`, `time_split`), and the calls are nested
⌈log₂ n⌉ + 1 deep.  Numbers are only compared and copied, so their size does not matter.
-/


namespace Light

variable {lim : Limits} {P : Program}

namespace MergeSort

/-- The local variables of sort: the arguments n, a and fr; h = ⌈n/2⌉; and a local that takes the
results of the calls, which are not used. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Start : ℕ := 1
@[inherit_doc Len] abbrev Free : ℕ := 2
@[inherit_doc Len] abbrev Half : ℕ := 3
@[inherit_doc Len] abbrev Unused : ℕ := 4

end MergeSort

open MergeSort in
/-- The two sorted halves are merged into the cells from fr and copied back. -/
def sortJoin (pMerge pCopy : ℕ) : Stmt :=
  (Stmt.seq (
  .call pMerge [v Start, v Half, (Expr.op Op.add ( v Start ) ( v Half)), (Expr.op Op.sub ( v Len ) ( v Half)), v Free] Unused ) (
  .call pCopy [v Free, v Start, v Len] Unused
))

open MergeSort in
/-- sort(n, a, fr).  The parameters are the procedure numbers of sort itself, half, merge and
copy. -/
def sortBody (pSort pHalf pMerge pCopy : ℕ) : Stmt :=
  .ite ((Cond.lt (k 1 ) ( v Len))) (
    (Stmt.seq (
    .call pHalf [v Len] Half ) (Stmt.seq (
    .call pSort [v Half, v Start, v Free] Unused ) (Stmt.seq (
    .call pSort [(Expr.op Op.sub (v Len ) ( v Half)), (Expr.op Op.add ( v Start ) ( v Half)), v Free] Unused ) (
    sortJoin pMerge pCopy))))) .skip

/-- The time of sort. -/
def sortTime (n : ℕ) : ℕ := 61 * (n * Nat.clog 2 n) + 74 * (n - 1) + 4

namespace MergeSort

/-- The recursion for n ⌈log₂ n⌉. -/
theorem clog_split {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) / 2 * Nat.clog 2 ((n + 1) / 2) + (n - (n + 1) / 2) * Nat.clog 2 (n - (n + 1) / 2) + n
      ≤ n * Nat.clog 2 n := by
  have h1 : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
    simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
  have h2 : Nat.clog 2 (n - (n + 1) / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hh : (n + 1) / 2 ≤ n := by omega
  rw [h1]
  generalize (n + 1) / 2 = h at *
  generalize Nat.clog 2 h = c at *
  have a1 : (n - h) * Nat.clog 2 (n - h) ≤ (n - h) * c := Nat.mul_le_mul_left _ h2
  have a2 : h * c + (n - h) * c = n * c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have a3 : n * (c + 1) = n * c + n := by ring
  omega

/-- The program holds the four procedures. -/
structure Procs (P : Program) (pSort pHalf pMerge pCopy : ℕ) : Prop where
  sort : P[pSort]? = some (sortBody pSort pHalf pMerge pCopy)
  half : P[pHalf]? = some halfBody
  merge : P[pMerge]? = some mergeBody
  copy : P[pCopy]? = some copyBody

/-- The recursion for the number of steps. -/
theorem time_split {n : ℕ} (hn : 2 ≤ n) :
    61 * n + 70 + sortTime ((n + 1) / 2) + sortTime (n - (n + 1) / 2) ≤ sortTime n := by
  have := clog_split hn
  unfold sortTime
  omega

/-- What sort leaves: a sorted permutation of the list L at a; of the cells below fr only those of
the list may have changed. -/
def Sorted (μ : ℕ → ℤ) (a fr : ℕ) (L : List ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧
    KeptBut μ μ' fr a L.length

/-- A list of at most one number is sorted. -/
theorem sorted_refl {μ : ℕ → ℤ} {a fr : ℕ} {L : List ℤ} (hseg : Seg μ a L) (hL : L.length ≤ 1) :
    Sorted μ a fr L μ := by
  refine ⟨⟨L, hseg, .refl _, ?_⟩, .refl⟩
  match L, hL with
  | [], _ => exact .nil
  | [x], _ => exact List.pairwise_singleton _ _

/-- The two halves are sorted one after the other, merged into the cells from fr, and copied
back. -/
theorem sorted_merge {μ μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ} {a fr h m : ℕ} {L S₁ S₂ : List ℤ} (hh : h ≤ L.length)
    (hP₁ : S₁.Perm (L.take h)) (hO₁ : S₁.Pairwise (· ≤ ·))
    (hk₁ : KeptBut μ μ₁ fr a (L.take h).length) (hP₂ : S₂.Perm (L.drop h))
    (hO₂ : S₂.Pairwise (· ≤ ·)) (hk₂ : KeptBut μ₁ μ₂ fr (a + h) (L.drop h).length)
    (hk₃ : SameOutside μ₂ μ₃ fr m) (hS₄ : Seg μ₄ a (S₁.merge S₂))
    (hk₄ : SameOutside μ₃ μ₄ a L.length) : Sorted μ a fr L μ₄ := by
  refine ⟨⟨S₁.merge S₂, hS₄, ?_, hO₁.merge hO₂⟩, fun c hc => ?_⟩
  · calc (S₁.merge S₂).Perm (S₁ ++ S₂) := List.merge_perm_append _
      _ |>.Perm (L.take h ++ L.drop h) := hP₁.append hP₂
      _ = L := List.take_append_drop h L
  · have hl₁ : (L.take h).length = h := by simp; omega
    have hl₂ : (L.drop h).length = L.length - h := by simp
    have := hc.2
    rw [hk₄ c hc.2, hk₃ c (Or.inl hc.1), hk₂ c ⟨hc.1, by omega⟩, hk₁ c ⟨hc.1, by omega⟩]

variable {pSort pHalf pMerge pCopy : ℕ}

/-- Two lists, one after the other in the memory, are merged into the cells from fr and copied
back. -/
theorem join_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) {d a fr h n : ℕ} {r : ℤ} {S₁ S₂ : List ℤ} {μ : ℕ → ℤ}
    (hl₁ : S₁.length = h) (hl₂ : S₂.length = n - h) (hh : h ≤ n) (hn : 1 ≤ n) (hS₁ : Seg μ a S₁)
    (hS₂ : Seg μ (a + h) S₂) (haf : a + n ≤ fr) (hfr : fr + n ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d (sortJoin pMerge pCopy) ⟨frame [n, a, fr, h, r], μ⟩ (56 * n + 34) fun σ' =>
      ∃ μ' : ℕ → ℤ, SameOutside μ μ' fr n ∧ Seg σ'.mem a (S₁.merge S₂) ∧
        SameOutside μ' σ'.mem a n := by
  have hlm : (S₁.merge S₂).length = n := by rw [List.length_merge]; omega
  -- merge(a, h, a + h, n - h, fr)
  have hmerge := merge_meets (d := d + 1) C.merge (a := a) (b := a + h) (dst := fr) (l := S₁)
    (r := S₂) ⟨hw, hS₁, hS₂, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  rw [hl₁, hl₂, show h + (n - h) = n by omega] at hmerge
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hmerge _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hmerge ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hseg, hk₁⟩; try with_unfolding_none refine Ends.skip ?_))
  -- copy(fr, a, n)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((copy_meets C.copy (src := fr) (dst := a) (n := n) hw (by omega) (by omega) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (copy_meets C.copy (src := fr) (dst := a) (n := n) hw (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hcopy, hk₂⟩; try with_unfolding_none refine Ends.skip ?_))
  exact ⟨μ₁, hk₁, fun i hi => (hcopy i (by omega)).trans (hseg i hi), hk₂⟩

/-- The body of sort, given that the procedure sorts the lists of at most half the length, rounded
up. -/
theorem body_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {d a fr : ℕ} {L : List ℤ}
    {μ : ℕ → ℤ} (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space)
    (hd : d < lim.depth)
    (ih : ∀ (a' : ℕ) (L' : List ℤ) (μ' : ℕ → ℤ), 1 < L.length → 2 * L'.length ≤ L.length + 1 →
      Seg μ' a' L' → a' + L'.length ≤ fr →
      Meets lim P pSort (d + 1) [L'.length, a', fr] μ' (sortTime L'.length) fun _ =>
        Sorted μ' a' fr L') :
    Ends lim P d (sortBody pSort pHalf pMerge pCopy) ⟨frame [L.length, a, fr], μ⟩
      (sortTime L.length) fun σ' => Sorted μ a fr L σ'.mem := by
  -- if 1 < n
  refine Ends.iteLast (fun hc => ?_) (fun hc => Ends.skip (sorted_refl hseg (by simpa using hc)))
    (hT := by simp [sortTime])
  have hn : 1 < L.length := by simpa using hc
  have htime := time_split hn
  have hhalf := half_meets (d := d + 1) C.half μ (h := L.length)
    (le_trans (by exact_mod_cast (by omega : L.length + 1 ≤ lim.space)) hw)
  have hlt : (L.length + 1) / 2 < L.length := by omega
  have hpos : 1 ≤ (L.length + 1) / 2 := by omega
  have htwice : 2 * ((L.length + 1) / 2) ≤ L.length + 1 := by omega
  have htwice' : L.length ≤ 2 * ((L.length + 1) / 2) := by omega
  generalize (L.length + 1) / 2 = h at *
  have hl₁ : (L.take h).length = h := by simp; omega
  have hl₂ : (L.drop h).length = L.length - h := by simp
  -- h := half(n)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hhalf _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hhalf ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₀ ⟨rfl, hμ₀⟩; try with_unfolding_none refine Ends.skip ?_))
  obtain rfl : μ = μ₀ := hμ₀.symm
  -- sort(h, a, fr)
  have hsort₁ := ih a (L.take h) μ hn (by omega) (hseg.take h) (by omega)
  rw [hl₁] at hsort₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsort₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsort₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨⟨S₁, hS₁, hP₁, hO₁⟩, hk₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hseg₂ : Seg μ₁ (a + h) (L.drop h) :=
    (hseg.drop h).congr fun i hi => hk₁ _ ⟨by omega, Or.inr (by omega)⟩
  -- sort(n - h, a + h, fr)
  have hsort₂ := ih (a + h) (L.drop h) μ₁ hn (by omega) hseg₂ (by omega)
  rw [hl₂] at hsort₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsort₂ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsort₂ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨⟨S₂, hS₂, hP₂, hO₂⟩, hk₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hlS₁ := hP₁.length_eq
  have hS₁' : Seg μ₂ a S₁ := hS₁.congr fun i hi => hk₂ _ ⟨by omega, Or.inl (by omega)⟩
  -- merge and copy
  refine (join_ends C hw (hP₁.length_eq.trans hl₁) (hP₂.length_eq.trans hl₂) hlt.le hn.le hS₁' hS₂
    haf hfr hd).mono (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))) ?_
  rintro _ ⟨μ₃, hk₃, hS₄, hk₄⟩
  exact sorted_merge hlt.le hP₁ hO₁ hk₁ hP₂ hO₂ hk₂ hk₃ hS₄ hk₄

/-- **sort(n, a, fr)** leaves a sorted permutation of the list at a.  Of the cells below fr only the
n cells from a may change; the n cells from fr are used. -/
theorem _root_.Light.sort_meets (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {a fr : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space) :
    ∀ d, d + Nat.clog 2 L.length + 1 ≤ lim.depth →
      Meets lim P pSort d [L.length, a, fr] μ (sortTime L.length) fun _ => Sorted μ a fr L := by
  induction hn : L.length using Nat.strong_induction_on generalizing a L μ with
  | _ n ih =>
    subst hn
    intro d hd
    refine Meets.of_body C.sort (body_ends C hw h1 hseg haf hfr (by omega)
      fun a' L' μ' hn hhalf hseg' haf' =>
        ih L'.length (by omega) hseg' haf' (by omega) rfl (d + 1) ?_)
    -- one level of calls fewer for half the length
    have hclog : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 := by
      simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
    have := Nat.clog_mono_right 2 (by omega : L'.length ≤ (L.length + 1) / 2)
    omega

end MergeSort

end Light
end

section
/-! unit: Submission.ThreeSum.LightNormalize (from Submission/Submission/ThreeSum/LightNormalize.lean) -/

/-!
# Sorting and deduplicating a single already separated color class

The merge-sort implementation and proof are reused unchanged from the
attached upstream `ThreeSumApsp/Lang/Lib/Merge{,Sort}.lean` sources. The new
linear procedure removes adjacent repeats from the sorted output. The
original membership equivalence is retained, which is the witness needed
by the three-color reduction. Duplicates are removed only inside a class.
-/

namespace ThreeSum.LightNormalize

open Light

variable {lim : Limits} {P : Program}

def emitBody (pSelf : ℕ) : Stmt :=
  (Stmt.seq (
  .store (v 2) (M (v 0)) ) (Stmt.seq (
  .call pSelf [(Expr.op Op.add (v 0 ) ( k 1)),(Expr.op Op.sub (v 1 ) ( k 1)),(Expr.op Op.add (v 2 ) ( k 1))] 3 ) (
  .set 0 ((Expr.op Op.add (v 3 ) ( k 1)))
)))

/-- Arguments: sorted source, length, output. The last occurrence of each
value is retained, matching `List.dedup`. -/
def dedupBody (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 1)))
    (.ite ((Cond.lt (k 1 ) ( v 1)))
      (.ite ((Cond.eq (M (v 0) ) ( M ((Expr.op Op.add (v 0 ) ( k 1))))))
        (.call pSelf [(Expr.op Op.add (v 0 ) ( k 1)),(Expr.op Op.sub (v 1 ) ( k 1)),v 2] 0)
        (emitBody pSelf))
      (emitBody pSelf))
    (.set 0 (k 0))

def dedupTime (n : ℕ) : ℕ := 200*n+30

theorem sorted_head_not_mem {x y : ℤ} {zs : List ℤ}
    (hs : (x::y::zs).Pairwise (· ≤ ·)) (hne : x ≠ y) : x ∉ y::zs := by
  simp only [List.pairwise_cons] at hs
  intro hx
  rcases List.mem_cons.mp hx with hxy | hx
  · exact hne hxy
  · exact hne (le_antisymm (hs.1 y (by simp)) (hs.2.1 x hx))

theorem dedup_strict {L : List ℤ} (hs : L.Pairwise (· ≤ ·)) :
    L.dedup.Pairwise (· < ·) := by
  have hle := hs.sublist (List.dedup_sublist L)
  have hne := List.nodup_dedup L
  exact (List.pairwise_and_iff.mpr ⟨hle,hne⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem dedup_meets {pDedup : ℕ}
    (hprog : P[pDedup]? = some (dedupBody pDedup))
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) :
    ∀ (L : List ℤ) (μ : ℕ → ℤ) (src dst d : ℕ),
      L.Pairwise (· ≤ ·) → Seg μ src L → src+L.length ≤ dst →
      dst+L.length ≤ lim.space → d+L.length ≤ lim.depth →
      Meets lim P pDedup d [src,L.length,dst] μ (dedupTime L.length)
        (fun r μ' => r = (L.dedup.length : ℤ) ∧ Seg μ' dst L.dedup ∧
          SameOutside μ μ' dst L.length) := by
  intro L
  induction L with
  | nil =>
      intro μ src dst d hs hseg hsep hspace hd
      apply Meets.of_body hprog
      unfold dedupBody dedupTime
      refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x zs ih =>
      intro μ src dst d hs hseg hsep hspace hd
      have hlen : (x::zs).length = zs.length+1 := rfl
      have hzs := hs.tail
      have hsource := (seg_cons.mp hseg).1
      have htail := (seg_cons.mp hseg).2
      have hsmall := (List.dedup_sublist zs).length_le
      have hemit :
          Ends lim P d (emitBody pDedup) ⟨frame [src,zs.length+1,dst],μ⟩
            (200*zs.length+180)
            (fun σ => σ.loc 0 = ((x::zs.dedup).length : ℤ) ∧
              Seg σ.mem dst (x::zs.dedup) ∧ SameOutside μ σ.mem dst (zs.length+1)) := by
        unfold emitBody
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst x ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsource, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsource, dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsource, dedupTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        have htail' : Seg (Function.update μ dst x) (src+1) zs := by
          intro i hi
          rw [Function.update_of_ne (by omega)]
          exact htail i hi
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih (Function.update μ dst x) (src+1) (dst+1) (d+1) hzs htail' (by omega) (by omega) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih (Function.update μ dst x) (src+1) (dst+1) (d+1) hzs htail' (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, dedupTime] <;> omega)
      on_goal -1 => (rintro count μ' ⟨hcount,hout,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (zs.dedup.length+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, dedupTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp,?_,?_⟩
        · rw [seg_cons]
          refine ⟨?_,hout⟩
          change μ' dst = x
          rw [hkeep dst (Or.inl (by omega)),Function.update_self]
        · intro a ha
          change μ' a = μ a
          rw [hkeep a (by omega),Function.update_of_ne (by omega)]
      apply Meets.of_body hprog
      unfold dedupBody dedupTime
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
      cases zs with
      | nil =>
          refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
          simpa using hemit.mono (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))) (fun _ h => h)
      | cons y ys =>
          have hysLen : (y::ys).length = ys.length+1 := rfl
          have hnext : μ (src+1) = y := (seg_cons.mp htail).1
          refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (x = y) (fun hxy => ?_) (fun hxy => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsource, hnext, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsource, hnext, dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsource, hnext, dedupTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
          · have hdedup : (x::y::ys).dedup = (y::ys).dedup :=
              List.dedup_cons_of_mem (by simp [hxy])
            (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih μ (src+1) dst (d+1) hzs htail (by omega) (by omega) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih μ (src+1) dst (d+1) hzs htail (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, dedupTime] <;> omega)
      on_goal -1 => (rintro count μ' ⟨hcount,hout,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
            refine ⟨by simpa [hdedup] using hcount,by simpa [hdedup] using hout,?_⟩
            exact hkeep.mono le_rfl (by simp)
          · have hdedup : (x::y::ys).dedup = x::(y::ys).dedup :=
              List.dedup_cons_of_notMem (sorted_head_not_mem hs hxy)
            (focus
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      first | refine Ends.pieceThen hemit ?_ ?_ | refine Ends.pieceLast hemit ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => rintro σ h)
            with_unfolding_none refine Ends.skip ?_
            exact ⟨by simpa [hdedup] using h.1,by simpa [hdedup] using h.2.1,h.2.2⟩

/-- Arguments: class source, class length, normalized output, merge scratch. -/
def body (pSort pDedup : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSort [v 1,v 0,v 3] 4 ) (
  .call pDedup [v 0,v 1,v 2] 0
))

def time (n : ℕ) : ℕ := sortTime n+dedupTime n+80
def space (work n : ℕ) : ℕ := work+n

structure Procs (P : Program) (pMain : ℕ) where
  pSort : ℕ
  pHalf : ℕ
  pMerge : ℕ
  pCopy : ℕ
  pDedup : ℕ
  sort : MergeSort.Procs P pSort pHalf pMerge pCopy
  dedup : P[pDedup]? = some (dedupBody pDedup)
  main : P[pMain]? = some (body pSort pDedup)

theorem Procs.meets {pMain src dst work d : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (C : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (hseg : Seg μ src L) (hsep : src+L.length ≤ dst)
    (hwork : dst+L.length ≤ work) (hspace : space work L.length ≤ lim.space)
    (hd : d+L.length+Nat.clog 2 L.length+2 ≤ lim.depth) :
    Meets lim P pMain d [src,L.length,dst,work] μ (time L.length)
      (fun r μ' => ∃ out : List ℤ,
        r = (out.length : ℤ) ∧ Seg μ' dst out ∧ out.Pairwise (· < ·) ∧
        out.length ≤ L.length ∧ (∀ z, z ∈ out ↔ z ∈ L) ∧
        ∀ a, a < work → (a < src ∨ src+L.length ≤ a) →
          (a < dst ∨ dst+L.length ≤ a) → μ' a = μ a) := by
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((sort_meets (d := d+1) (a := src) (fr := work) C.sort hw h1 hseg (by omega) (by exact hspace) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (sort_meets (d := d+1) (a := src) (fr := work) C.sort hw h1 hseg (by omega) (by exact hspace) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sortTime, dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [sortTime, dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, sortTime, dedupTime, space] <;> omega)
      on_goal -1 => (rintro unused μ₁ ⟨⟨sorted,hsortedSeg,hperm,hsorted⟩,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hlen := hperm.length_eq
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((dedup_meets C.dedup hw h1 sorted μ₁ src dst (d+1) hsorted hsortedSeg (by omega) (by unfold space at hspace; omega) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (dedup_meets C.dedup hw h1 sorted μ₁ src dst (d+1) hsorted hsortedSeg (by omega) (by unfold space at hspace; omega) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen, sortTime, dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlen, sortTime, dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlen, sortTime, dedupTime] <;> omega)
      on_goal -1 => (rintro count μ₂ ⟨hcount,hout,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨sorted.dedup,hcount,hout,dedup_strict hsorted,?_,?_,?_⟩
  · exact (List.dedup_sublist sorted).length_le.trans hlen.le
  · intro z
    exact List.mem_dedup.trans hperm.mem_iff
  · intro a ha hsrc hdst
    change μ₂ a = μ a
    rw [hkeep₂ a (by simpa [hlen] using hdst)]
    exact hkeep₁ a ⟨ha,hsrc⟩

def program : Program :=
  [body 1 5,sortBody 1 2 3 4,halfBody,mergeBody,copyBody,dedupBody 5]

def program_procs : Procs program 0 := ⟨1,2,3,4,5,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_meets {src dst work d : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (hseg : Seg μ src L) (hsep : src+L.length ≤ dst)
    (hwork : dst+L.length ≤ work) (hspace : space work L.length ≤ lim.space)
    (hd : d+L.length+Nat.clog 2 L.length+2 ≤ lim.depth) :
    Meets lim program 0 d [src,L.length,dst,work] μ (time L.length)
      (fun r μ' => ∃ out : List ℤ,
        r = (out.length : ℤ) ∧ Seg μ' dst out ∧ out.Pairwise (· < ·) ∧
        out.length ≤ L.length ∧ (∀ z, z ∈ out ↔ z ∈ L) ∧
        ∀ a, a < work → (a < src ∨ src+L.length ≤ a) →
          (a < dst ∨ dst+L.length ≤ a) → μ' a = μ a) :=
  program_procs.meets hw h1 hseg hsep hwork hspace hd

theorem time_bound (n : ℕ) : time n ≤ 400*(n+1)*(Nat.clog 2 n+1) := by
  have hsub : n-1 ≤ n := Nat.sub_le _ _
  unfold time sortTime dedupTime
  nlinarith

end ThreeSum.LightNormalize
end

section
/-! unit: Submission.ThreeSum.LightSmallDivide (from Submission/Submission/ThreeSum/LightSmallDivide.lean) -/

/-!
# Exact natural quotient by a small counting loop

This helper is used for size parameters whose numerator is logarithmic in
the original input length. Its time is linear in the quotient, explicitly
charged below. A zero divisor returns zero, matching natural division.
-/

namespace ThreeSum.LightSmallDivide

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 1)))
    ((Stmt.seq (.set 2 (k 0) ) (Stmt.seq (
      .while ((Cond.le ((Expr.op Op.mul (((Expr.op Op.add (v 2 ) ( k 1))) ) ( v 1)) ) ( v 0))) (.set 2 ((Expr.op Op.add (v 2 ) ( k 1)))) ) (
      .set 0 (v 2)))))
    (.set 0 (k 0))

def time (a b : ℕ) : ℕ := 20*(a/b+1)+20

theorem meets {p a b : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (hword : ((a+b+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [a,b] μ (time a b)
      (fun r μ' => r = ((a/b : ℕ) : ℤ) ∧ μ' = μ) := by
  have hdiv : a/b ≤ a := Nat.div_le_self a b
  apply Meets.of_body hp
  unfold body time
  refine Ends.iteLast (fun hbZ => ?_) (fun hzeroZ => ?_)
  · have hbp : (0 : ℤ) < (b : ℤ) := by simpa using hbZ
    have hb : 0 < b := by exact_mod_cast hbp
    have hlast : a < (a/b+1)*b := by
      have hmod := Nat.mod_lt a hb
      have hsum := Nat.mod_add_div a b
      nlinarith
    have hprod : ∀ i ≤ a/b, (i+1)*b ≤ a+b := by
      intro i hi
      have hmul := Nat.mul_le_mul_right b hi
      have hh := Nat.div_mul_le_self a b
      nlinarith
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine Ends.next _ (Ends.whileBlock
      (fun i σ => σ = ⟨frame [a,b,i],μ⟩) (a/b) (by simp)
      ?round ?done le_rfl)
    case round =>
      rintro i _ hi rfl
      have hc : (i+1)*b ≤ a := by
        have hmul := Nat.mul_le_mul_right b (show i+1 ≤ a/b by omega)
        exact hmul.trans (Nat.div_mul_le_self a b)
      have hcZ : ((i : ℤ)+1)*(b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hc
      have hnonneg : (0 : ℤ) ≤ ((i : ℤ)+1)*(b : ℤ) := by positivity
      exact ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),
        by simp [update_frame_setLocal]⟩
    case done =>
      rintro _ rfl
      have hstop : (a : ℤ) < ((a : ℤ)/(b : ℤ)+1)*(b : ℤ) := by exact_mod_cast hlast
      have hfit : (((a/b : ℕ) : ℤ)+1)*(b : ℤ) ≤ (a : ℤ)+(b : ℤ) := by
        exact_mod_cast hprod (a/b) le_rfl
      have hnonneg : (0 : ℤ) ≤ (((a/b : ℕ) : ℤ)+1)*(b : ℤ) := by positivity
      have hqnonneg : (0 : ℤ) ≤ (a : ℤ)/(b : ℤ) := by
        rw [← Int.natCast_ediv]
        exact Int.natCast_nonneg _
      have hfitInt : ((a : ℤ)/(b : ℤ)+1)*(b : ℤ) ≤ (a : ℤ)+(b : ℤ) := by
        exact_mod_cast hprod (a/b) le_rfl
      refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (a/b : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,rfl⟩
  · have hbp : ¬(0 : ℤ) < (b : ℤ) := by simpa using hzeroZ
    have hb : b=0 := by omega
    subst b
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,rfl⟩

def program : Program := [body]

theorem program_meets {a b : ℕ} (μ : ℕ → ℤ)
    (hword : ((a+b+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [a,b] μ (time a b)
      (fun r μ' => r = ((a/b : ℕ) : ℤ) ∧ μ' = μ) :=
  meets rfl μ hword

theorem time_bound (a b : ℕ) : time a b ≤ 20*a+40 := by
  have h := Nat.div_le_self a b
  unfold time
  omega

end ThreeSum.LightSmallDivide
end

section
/-! unit: Submission.ThreeSum.LightBandPartition (from Submission/Submission/ThreeSum/LightBandPartition.lean) -/

/-!
# Constructing consecutive band endpoints in actual memory

The program computes the number of bands itself. Its quotient loop is charged
linearly in that number, and both endpoint passes issue bounded-address
loads from the sorted source. Output arrays reserve `n` cells each; only the
computed band count is populated.
-/

namespace ThreeSum.LightBandPartition

open Light ThreeSum.BandPartition

variable {lim : Limits} {P : Program}

def lowerBody : Stmt :=
  pass 4 (v 2) (v 1) (M ((Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 4 ) ( v 3))))))

def lowerTime (m : ℕ) : ℕ := 25*m+6

theorem lower_meets {p src dst n g d : ℕ} (hp : P[p]? = some lowerBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hdst : dst+size n g ≤ lim.space)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src,dst,size n g,g] μ (lowerTime (size n g))
      (fun _ μ' => (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        SameOutside μ μ' dst (size n g)) := by
  apply Meets.of_body hp
  unfold lowerBody
  refine Ends.pass (fun i => f (start g i)) (fun i hi => ?_)
    ⟨fun i hi => by exact wrote_done (μ := μ) (dst := dst) (f := fun i => f (start g i)) hi,
      by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime] <;> first | omega | (ring_nf; omega))))
  have hidx : i*g < n := start_lt hg hi
  have haddr : ((src : ℤ)+(i : ℤ)*(g : ℤ)).toNat = src+i*g := by
    rw [← Nat.cast_mul,toNat_natCast_add_natCast]
  have hr : wrote μ dst (fun i => f (start g i)) i (src+i*g) = f (start g i) := by
    rw [wrote_rest (by omega)]
    exact hread _ hidx
  have hmulN : (0 : ℤ) ≤ (i : ℤ)*(g : ℤ) := by positivity
  have hmulBound : (i : ℤ)*(g : ℤ) < (n : ℤ) := by exact_mod_cast hidx
  ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr, hr] <;> omega)

def upperBody : Stmt :=
  .for 5 (v 4) (
    (Stmt.seq (
    .set 6 ((Expr.op Op.mul (((Expr.op Op.add (v 5 ) ( k 1))) ) ( v 2))) ) (Stmt.seq (
    .ite ((Cond.lt (v 1 ) ( v 6))) (.set 6 (v 1)) .skip ) (
    .store ((Expr.op Op.add (v 3 ) ( v 5))) (M ((Expr.op Op.add (v 0 ) ( (Expr.op Op.sub (v 6 ) ( k 1))))))))))

def upperTime (m : ℕ) : ℕ := 100*m+6

theorem upper_meets {p src dst n g d : ℕ} (hp : P[p]? = some upperBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hdst : dst+size n g ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src,n,g,dst,size n g] μ (upperTime (size n g))
      (fun _ μ' => (∀ i < size n g, μ' (dst+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (size n g)) := by
  let F := fun i => f (stop n g i-1)
  apply Meets.of_body hp
  unfold upperBody upperTime
  refine Ends.for
    (fun i σ => ∃ q : ℕ,
      σ = ⟨frame [src,n,g,dst,size n g,i,q],wrote μ dst F i⟩)
    (size n g) 92 ?start ?round ?done ?bound
  case start =>
    refine ⟨0,?_⟩
    simp [update_frame_setLocal,wrote_zero]
    simpa using (frame_append_zeros [src,n,g,dst,size n g,0] 1).symm
  case round =>
    rintro i _ hi _ ⟨q,rfl⟩
    have hidx : i*g < n := start_lt hg hi
    have hsmall : size n g ≤ n := size_le _ _
    have hnextBound : (i+1)*g ≤ n+g := by nlinarith
    have hnextNonneg : (0 : ℤ) ≤ ((i : ℤ)+1)*(g : ℤ) := by positivity
    have hnextWord : ((i : ℤ)+1)*(g : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast (show (i+1)*g ≤ n+g+2 by omega) :
        ((i : ℤ)+1)*(g : ℤ) ≤ ((n+g+2 : ℕ) : ℤ)).trans hword
    have hstopN := stop_le n g i
    have hstopPos : 0 < stop n g i := by have := start_lt_stop hg hi; omega
    have hstopI := stop_sub_one_lt hg hi
    have hstore (q : ℕ) (hq : q = stop n g i) :
        Ends lim P d (.store ((Expr.op Op.add (v 3 ) ( v 5))) (M ((Expr.op Op.add (v 0 ) ( (Expr.op Op.sub (v 6 ) ( k 1)))))))
          ⟨frame [src,n,g,dst,size n g,i,q],wrote μ dst F i⟩ 40
          (fun σ => σ.loc 5 = (i : ℤ) ∧ ∃ r : ℕ,
            {σ with loc := Function.update σ.loc 5 ((i : ℤ)+1)} =
              ⟨frame [src,n,g,dst,size n g,i+1,r],wrote μ dst F (i+1)⟩) := by
      subst q
      have haddr : ((src : ℤ)+(stop n g i : ℤ)-1).toNat = src+(stop n g i-1) := by
        rw [show (src : ℤ)+(stop n g i : ℤ)-1 = ((src+(stop n g i-1) : ℕ) : ℤ) by omega,
          Int.toNat_natCast]
      have hr : wrote μ dst F i (src+(stop n g i-1)) = F i := by
        have houtside : Outside dst i (src+(stop n g i-1)) := by omega
        rw [wrote_rest houtside]
        exact hread _ hstopI
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (F i) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, hr, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr, hr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); (try simp [Limits.Addr, abs_le, -abs_mul, haddr, hr]) <;> ((try (rw [show ((src : ℤ) + (((stop n g i : ℕ) : ℤ) - 1)) = (((src : ℤ) + ((stop n g i : ℕ) : ℤ)) - 1) from by ring, haddr, hr]; exact ⟨⟨by omega, by omega⟩, ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, rfl⟩, by omega⟩)) <;> try omega))
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp,stop n g i,by simp [update_frame_setLocal,wrote_succ]⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((i+1)*g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((n : ℤ) < (((i+1)*g : ℕ) : ℤ)) (fun hn => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hmin : stop n g i = n := by unfold stop; omega
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus (refine Ends.pieceLast (hstore n hmin.symm) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
    · have hmin : stop n g i = (i+1)*g := by unfold stop; omega
      (focus (refine Ends.pieceLast (hstore ((i+1)*g) hmin.symm) (fun _ h => h) ?_; on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
  case done =>
    rintro _ _ ⟨q,rfl⟩
    exact ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := F) hi,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
  case bound =>
    rintro i _ _ _ ⟨q,rfl⟩
    simp

def body (pDivide pLower pUpper : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 1)))
    ((Stmt.seq (.call pDivide [(Expr.op Op.sub (v 1 ) ( k 1)),v 2] 4 ) (Stmt.seq (
      .set 4 ((Expr.op Op.add (v 4 ) ( k 1))) ) (Stmt.seq (
      .set 5 ((Expr.op Op.add (v 3 ) ( v 1))) ) (Stmt.seq (
      .call pLower [v 0,v 3,v 4,v 2] 6 ) (Stmt.seq (
      .call pUpper [v 0,v 1,v 2,v 5,v 4] 6 ) (
      .set 0 (v 4))))))))
    (.set 0 (k 0))

def time (n g : ℕ) : ℕ :=
  LightSmallDivide.time (n-1) g+lowerTime (size n g)+upperTime (size n g)+100

theorem meets {pMain pDivide pLower pUpper src dst n g d : ℕ}
    (hmain : P[pMain]? = some (body pDivide pLower pUpper))
    (hdiv : P[pDivide]? = some LightSmallDivide.body)
    (hlower : P[pLower]? = some lowerBody) (hupper : P[pUpper]? = some upperBody)
    (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hspace : dst+2*n ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) (hd : d+1 ≤ lim.depth) :
    Meets lim P pMain d [src,n,g,dst] μ (time n g)
      (fun r μ' => r = (size n g : ℤ) ∧
        (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        (∀ i < size n g, μ' (dst+n+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (2*n)) := by
  have hm := size_le n g
  have hdv := Nat.div_le_self (n-1) g
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ) < (n : ℤ)) (fun hn => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hnN : n ≠ 0 := by omega
    have hmval : size n g = (n-1)/g+1 := by simp [size,hnN]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := n-1) (b := g) hdiv μ ((Int.ofNat_le.mpr (by omega : n-1+g+2 ≤ n+g+2)).trans hword)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := n-1) (b := g) hdiv μ ((Int.ofNat_le.mpr (by omega : n-1+g+2 ≤ n+g+2)).trans hword)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro q μ₀ ⟨hq,hmem₀⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₀
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmval, hq, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmval, hq, lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmval, hq, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst+n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((lower_meets (d := d+1) hlower μ f hw hg hsrc (by omega) hread) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (lower_meets (d := d+1) hlower μ f hw hg hsrc (by omega) hread) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro unused μ₁ ⟨hlo,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hread₁ : ∀ i < n, μ₁ (src+i) = f i := by
      intro i hi
      rw [hkeep₁ (src+i) (Or.inl (by omega))]
      exact hread i hi
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((upper_meets (d := d+1) (dst := dst+n) hupper μ₁ f hw hg (by omega) (by omega) hword hread₁) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (upper_meets (d := d+1) (dst := dst+n) hupper μ₁ f hw hg (by omega) (by omega) hword hread₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro unused μ₂ ⟨hhi,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size n g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨rfl,?_,hhi,?_⟩
    · intro i hi
      change μ₂ (dst+i) = _
      rw [hkeep₂ (dst+i) (Or.inl (by omega))]
      exact hlo i hi
    · intro a ha
      change μ₂ a = μ a
      rw [hkeep₂ a (by omega),hkeep₁ a (by omega)]
  · have hnN : n = 0 := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowerTime, upperTime, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [lowerTime, upperTime, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, lowerTime, upperTime, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp [size,hnN],?_,?_,SameOutside.refl⟩ <;> simp [size,hnN]

def program : Program := [body 1 2 3,LightSmallDivide.body,lowerBody,upperBody]

theorem program_meets {src dst n g d : ℕ} (μ : ℕ → ℤ) (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+n ≤ dst) (hspace : dst+2*n ≤ lim.space)
    (hword : ((n+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = f i) (hd : d+1 ≤ lim.depth) :
    Meets lim program 0 d [src,n,g,dst] μ (time n g)
      (fun r μ' => r = (size n g : ℤ) ∧
        (∀ i < size n g, μ' (dst+i) = f (start g i)) ∧
        (∀ i < size n g, μ' (dst+n+i) = f (stop n g i-1)) ∧
        SameOutside μ μ' dst (2*n)) :=
  meets rfl rfl rfl rfl μ f hw hg hsrc hspace hword hread hd

theorem time_bound (n g : ℕ) : time n g ≤ 200*n+200 := by
  have hm := size_le n g
  have hdiv := LightSmallDivide.time_bound (n-1) g
  have hsub : n-1 ≤ n := Nat.sub_le _ _
  unfold time lowerTime upperTime
  omega

end ThreeSum.LightBandPartition
end

section
/-! unit: Submission.ThreeSum.LightSortedBands (from Submission/Submission/ThreeSum/LightSortedBands.lean) -/

/-!
# Normalizing one color class and constructing all its band endpoints

This closed eleven-procedure program joins the actual merge sort, adjacent
deduplication, quotient computation, and endpoint passes. It writes the
distinct-value length and band count in a two-cell header. The following
cells are the lower endpoints and, after the distinct-value length, the
upper endpoints. The membership witness still refers to the original class.
-/

namespace ThreeSum.LightSortedBands

open Light ThreeSum.BandPartition

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {lim : Limits} {P : Program}

theorem getD_strict {L : List ℤ} (hs : L.Pairwise (· < ·)) :
    ∀ i j, i < j → j < L.length → L.getD i 0 < L.getD j 0 := by
  intro i j hij hj
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hs i j (by omega) hj hij

def Prepared (μ : ℕ → ℤ) (values endpoints g : ℕ) (original : List ℤ) : Prop :=
  ∃ L : List ℤ,
    Seg μ values L ∧ L.Pairwise (· < ·) ∧ L.length ≤ original.length ∧
    (∀ z, z ∈ L ↔ z ∈ original) ∧
    μ endpoints = (L.length : ℤ) ∧ μ (endpoints+1) = (size L.length g : ℤ) ∧
    (∀ i < size L.length g, μ (endpoints+2+i) = L.getD (start g i) 0) ∧
    (∀ i < size L.length g, μ (endpoints+2+L.length+i) = L.getD (stop L.length g i-1) 0)

/-- Arguments: class source and length, band size, values output, endpoint
header, merge scratch. -/
def body (pNormalize pPartition : ℕ) : Stmt :=
  (Stmt.seq (
  .call pNormalize [v 0,v 1,v 3,v 5] 6 ) (Stmt.seq (
  .call pPartition [v 3,v 6,v 2,(Expr.op Op.add (v 4 ) ( k 2))] 7 ) (Stmt.seq (
  .store (v 4) (v 6) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 1))) (v 7) ) (
  .set 0 (v 7)
)))))

def time (n : ℕ) : ℕ := LightNormalize.time n+200*n+300
def space (work n : ℕ) : ℕ := work+n

structure Procs (P : Program) (pMain : ℕ) where
  pNormalize : ℕ
  pPartition : ℕ
  pDivide : ℕ
  pLower : ℕ
  pUpper : ℕ
  normalize : LightNormalize.Procs P pNormalize
  partition : P[pPartition]? = some (LightBandPartition.body pDivide pLower pUpper)
  divide : P[pDivide]? = some LightSmallDivide.body
  lower : P[pLower]? = some LightBandPartition.lowerBody
  upper : P[pUpper]? = some LightBandPartition.upperBody
  main : P[pMain]? = some (body pNormalize pPartition)

theorem Procs.meets {pMain src values endpoints work g d : ℕ}
    {μ : ℕ → ℤ} {original : List ℤ} (R : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+original.length ≤ values) (hvalues : values+original.length ≤ endpoints)
    (hendpoints : endpoints+2+2*original.length ≤ work)
    (hspace : space work original.length ≤ lim.space)
    (hword : ((original.length+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+original.length+Nat.clog 2 original.length+3 ≤ lim.depth)
    (hread : Seg μ src original) :
    Meets lim P pMain d [src,original.length,g,values,endpoints,work] μ (time original.length)
      (fun r μ' => r = μ' (endpoints+1) ∧ Prepared μ' values endpoints g original ∧
        ∀ a, a < work → (a < src ∨ src+original.length ≤ a) →
          (a < values ∨ values+original.length ≤ a) →
          (a < endpoints ∨ endpoints+2+2*original.length ≤ a) → μ' a = μ a) := by
  have h1 : (1 : ℤ) ≤ lim.word := by omega
  have hspace' : work+original.length ≤ lim.space := hspace
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.normalize.meets (d := d+1) (src := src) (dst := values) (work := work) hw h1 hread hsrc (by omega) hspace (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.normalize.meets (d := d+1) (src := src) (dst := values) (work := work) hw h1 hread hsrc (by omega) hspace (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightNormalize.time, sortTime, LightNormalize.dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> omega)
      on_goal -1 => (rintro len μ₁ ⟨L,hlen,hL,hstrict,hcount,hmem,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hLread : ∀ i < L.length, μ₁ (values+i) = L.getD i 0 := by
    intro i hi
    exact hL.getD hi 0
  have hpart := LightBandPartition.meets (d := d+1) (src := values) (dst := endpoints+2)
    R.partition R.divide R.lower R.upper μ₁ (fun i => L.getD i 0) hw hg
    (by omega) (by unfold space at hspace; omega)
    ((Int.ofNat_le.mpr (by omega : L.length+g+2 ≤ original.length+g+2)).trans hword)
    hLread (by omega)
  have hpartTime : LightBandPartition.time L.length g ≤ 200*original.length+200 :=
    (LightBandPartition.time_bound _ _).trans (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hpart.mono_time hpartTime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hpart.mono_time hpartTime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> omega)
      on_goal -1 => (rintro bands μ₂ ⟨hbands,hlo,hhi,hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hL₂ : Seg μ₂ values L := by
    intro i hi
    rw [hkept₂ (values+i) (Or.inl (by omega))]
    exact hL i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen endpoints (L.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlen, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (endpoints+1) (size L.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (size L.length g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbands, LightNormalize.time, sortTime, LightNormalize.dedupTime, space] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,⟨L,?_,hstrict,hcount,hmem,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    change Function.update (Function.update μ₂ endpoints (L.length : ℤ)) (endpoints+1)
      (size L.length g : ℤ) (values+i) = _
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hL₂ i hi
  · simp
  · simp
  · intro i hi
    change Function.update (Function.update μ₂ endpoints (L.length : ℤ)) (endpoints+1)
      (size L.length g : ℤ) (endpoints+2+i) = _
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hlo i hi
  · intro i hi
    change Function.update (Function.update μ₂ endpoints (L.length : ℤ)) (endpoints+1)
      (size L.length g : ℤ) (endpoints+2+L.length+i) = _
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hhi i hi
  · intro a ha hsrc hvalues hendpoints
    change Function.update (Function.update μ₂ endpoints (L.length : ℤ)) (endpoints+1)
      (size L.length g : ℤ) a = _
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hkept₂ a (by omega)]
    exact hkept₁ a ha hsrc hvalues

def program : Program :=
  [body 1 7,LightNormalize.body 2 6,sortBody 2 3 4 5,halfBody,mergeBody,copyBody,
    LightNormalize.dedupBody 6,LightBandPartition.body 8 9 10,
    LightSmallDivide.body,LightBandPartition.lowerBody,LightBandPartition.upperBody]

def program_procs : Procs program 0 where
  pNormalize := 1
  pPartition := 7
  pDivide := 8
  pLower := 9
  pUpper := 10
  normalize := ⟨2,3,4,5,6,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  partition := rfl
  divide := rfl
  lower := rfl
  upper := rfl
  main := rfl

theorem program_meets {src values endpoints work g d : ℕ}
    {μ : ℕ → ℤ} {original : List ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+original.length ≤ values) (hvalues : values+original.length ≤ endpoints)
    (hendpoints : endpoints+2+2*original.length ≤ work)
    (hspace : space work original.length ≤ lim.space)
    (hword : ((original.length+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+original.length+Nat.clog 2 original.length+3 ≤ lim.depth)
    (hread : Seg μ src original) :
    Meets lim program 0 d [src,original.length,g,values,endpoints,work] μ (time original.length)
      (fun r μ' => r = μ' (endpoints+1) ∧ Prepared μ' values endpoints g original ∧
        ∀ a, a < work → (a < src ∨ src+original.length ≤ a) →
          (a < values ∨ values+original.length ≤ a) →
          (a < endpoints ∨ endpoints+2+2*original.length ≤ a) → μ' a = μ a) :=
  program_procs.meets hw hg hsrc hvalues hendpoints hspace hword hd hread

/-- The constructed endpoint arrays directly instantiate the exact family
interface of the owner-listing machine. -/
theorem Prepared.family {μ : ℕ → ℤ} {values endpoints g : ℕ} {original : List ℤ}
    (h : Prepared μ values endpoints g original) (hg : 0 < g) :
    ∃ (L : List ℤ) (hs : L.Pairwise (· < ·)),
      Seg μ values L ∧ L.length ≤ original.length ∧ (∀ z, z ∈ L ↔ z ∈ original) ∧
      μ endpoints = (L.length : ℤ) ∧
      μ (endpoints+1) = (BandPartition.family (fun i => L.getD i 0) L.length g hg
        (getD_strict hs)).size ∧
      LightBandEnumeration.At μ (endpoints+2) (endpoints+2+L.length)
        (BandPartition.family (fun i => L.getD i 0) L.length g hg (getD_strict hs)) := by
  obtain ⟨L,hL,hs,hn,hmem,hlen,hcount,hlo,hhi⟩ := h
  exact ⟨L,hs,hL,hn,hmem,hlen,hcount,hlo,hhi⟩

/-- Later stages may alter other memory, provided the value and endpoint
regions of this class are retained. -/
theorem Prepared.transfer {μ μ' : ℕ → ℤ} {values endpoints g : ℕ} {original : List ℤ}
    (h : Prepared μ values endpoints g original)
    (hk : ∀ a, (values ≤ a ∧ a < values+original.length) ∨
      (endpoints ≤ a ∧ a < endpoints+2+2*original.length) → μ' a = μ a) :
    Prepared μ' values endpoints g original := by
  obtain ⟨L,hL,hs,hn,hmem,hlen,hcount,hlo,hhi⟩ := h
  refine ⟨L,?_,hs,hn,hmem,?_,?_,?_,?_⟩
  · intro i hi
    rw [hk (values+i) (Or.inl (by omega))]
    exact hL i hi
  · rw [hk endpoints (Or.inr (by omega))]
    exact hlen
  · rw [hk (endpoints+1) (Or.inr (by omega))]
    exact hcount
  · intro i hi
    have hm := size_le L.length g
    rw [hk (endpoints+2+i) (Or.inr (by omega))]
    exact hlo i hi
  · intro i hi
    have hm := size_le L.length g
    rw [hk (endpoints+2+L.length+i) (Or.inr (by omega))]
    exact hhi i hi

theorem Prepared.keep {μ μ' : ℕ → ℤ} {values endpoints g bound : ℕ}
    {original : List ℤ} (h : Prepared μ values endpoints g original)
    (hk : Kept μ μ' bound) (hv : values+original.length ≤ bound)
    (he : endpoints+2+2*original.length ≤ bound) : Prepared μ' values endpoints g original := by
  apply h.transfer
  intro a ha
  exact hk a (by rcases ha with ha | ha <;> omega)

theorem family_bounded {L original : List ℤ} {g U : ℕ} (hg : 0 < g)
    (hs : L.Pairwise (· < ·)) (hmem : ∀ z, z ∈ L ↔ z ∈ original)
    (hU : ∀ z ∈ original, |z| ≤ (U : ℤ)) :
    LightBandEnumeration.Bounded
      (BandPartition.family (fun i => L.getD i 0) L.length g hg (getD_strict hs)) U := by
  have hget (i : ℕ) (hi : i < L.length) : |L.getD i 0| ≤ (U : ℤ) := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hU _ ((hmem _).mp (List.getElem_mem hi))
  intro i hi
  exact ⟨hget _ (start_lt hg hi),hget _ (stop_sub_one_lt hg hi)⟩

/-- Membership witnesses from the original class lie in an emitted band.
Thus deduplication does not lose an original-position witness. -/
theorem family_covers {L original : List ℤ} {g : ℕ} (hg : 0 < g)
    (hs : L.Pairwise (· < ·)) (hmem : ∀ z, z ∈ L ↔ z ∈ original)
    {z : ℤ} (hz : z ∈ original) :
    let A := BandPartition.family (fun i => L.getD i 0) L.length g hg (getD_strict hs)
    ∃ i < A.size, A.lower i ≤ z ∧ z ≤ A.upper i := by
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp ((hmem z).mpr hz)
  refine ⟨i/g,index_lt_size hi,?_⟩
  have hc := BandPartition.covers (fun i => L.getD i 0) L.length g hg (getD_strict hs) hi
  simpa only [List.getD_eq_getElem _ _ hi,heq] using hc

theorem time_bound (n : ℕ) : time n ≤ 700*(n+1)*(Nat.clog 2 n+1) := by
  have h := LightNormalize.time_bound n
  unfold time
  nlinarith [Nat.zero_le (n*Nat.clog 2 n)]

end ThreeSum.LightSortedBands
end

section
/-! unit: Submission.ThreeSum.LightHeaderBands (from Submission/Submission/ThreeSum/LightHeaderBands.lean) -/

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
    [(Expr.op Op.add (v 0 ) ( k 2)),(Expr.op Op.add (Expr.op Op.add (v 0 ) ( k 2 )) ( M (v 0))),
      (Expr.op Op.add (
      v 1 ) ( k 2)),(Expr.op Op.add (Expr.op Op.add (v 1 ) ( k 2 )) ( M (v 1))),
      (Expr.op Op.add (
      v 2 ) ( k 2)),(Expr.op Op.add (Expr.op Op.add (v 2 ) ( k 2 )) ( M (v 2))),
      M ((Expr.op Op.add (v 0 ) ( k 1))),M ((Expr.op Op.add (v 1 ) ( k 1))),M ((Expr.op Op.add (v 2 ) ( k 1))),v 3] 0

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
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.enumerate.meets (d := d+1) A B C hw (by omega) ha (by omega) hb (by omega) hc hspace hword (by omega) hA hB hC hAU hBU hCU) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.enumerate.meets (d := d+1) A B C hw (by omega) ha (by omega) hb (by omega) hc hspace hword (by omega) hA hB hC hAU hBU hCU) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, han, has, hbn, hbs, hcn, hcs, LightBandEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [han, has, hbn, hbs, hcn, hcs, LightBandEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, han, has, hbn, hbs, hcn, hcs, LightBandEnumeration.time] <;> omega)
      on_goal -1 => (rintro result μ' hresult; try with_unfolding_none refine Ends.skip ?_))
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
end

section
/-! unit: Submission.ThreeSum.LightBandPreprocessing (from Submission/Submission/ThreeSum/LightBandPreprocessing.lean) -/

/-!
# Closed normalization and band listing for three supplied color classes

The three class arrays are sorted and deduplicated separately. Their actual
length/count headers then drive the actual owner-table enumerator. The program
has twenty fixed procedures. No sorting function, lookup function, or band
enumerator is supplied by the caller.
-/

namespace ThreeSum.LightBandPreprocessing

open Light ThreeSum.BandPartition

set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {lim : Limits} {P : Program}

def Represents (μ : ℕ → ℤ) (values endpoints g : ℕ) (hg : 0 < g)
    (original L : List ℤ) (hs : L.Pairwise (· < ·)) : Prop :=
  Seg μ values L ∧ L.length ≤ original.length ∧ (∀ z, z ∈ L ↔ z ∈ original) ∧
    LightHeaderBands.At μ endpoints L.length
      (family (fun i => L.getD i 0) L.length g hg (LightSortedBands.getD_strict hs))

def Output (μ : ℕ → ℤ) (av ae bv be cv ce dst g : ℕ) (hg : 0 < g)
    (originalA originalB originalC : List ℤ) (r : ℤ) : Prop :=
  ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·))
    (B : List ℤ) (hsB : B.Pairwise (· < ·))
    (C : List ℤ) (hsC : C.Pairwise (· < ·)),
      r = (LightBandEnumeration.count (size A.length g) (size B.length g) (size C.length g) : ℤ) ∧
      Represents μ av ae g hg originalA A hsA ∧
      Represents μ bv be g hg originalB B hsB ∧
      Represents μ cv ce g hg originalC C hsC ∧
      LightBandEnumeration.Tables μ dst
        (family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA))
        (family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB))
        (family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC))

theorem Represents.keep {μ μ' : ℕ → ℤ} {values endpoints g bound : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)}
    (h : Represents μ values endpoints g hg original L hs) (hk : Kept μ μ' bound)
    (hv : values+original.length ≤ bound) (he : endpoints+2+2*original.length ≤ bound) :
    Represents μ' values endpoints g hg original L hs := by
  obtain ⟨hseg,hn,hmem,hlen,hcount,hAt⟩ := h
  have hm := size_le L.length g
  refine ⟨?_,hn,hmem,?_,?_,?_⟩
  · intro i hi
    rw [hk (values+i) (by omega)]
    exact hseg i hi
  · rw [hk endpoints (by omega)]
    exact hlen
  · rw [hk (endpoints+1) (by omega)]
    exact hcount
  · exact hAt.keep hk (by change endpoints+2+size L.length g ≤ bound; omega)
      (by change endpoints+2+L.length+size L.length g ≤ bound; omega)

/-- Arguments: source/length pairs for A, B, C; band size; value/header
output pairs for A, B, C; common scratch and table output address. -/
def body (pPrepare pEnumerate : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPrepare [v 0,v 1,v 6,v 7,v 8,v 13] 14 ) (Stmt.seq (
  .call pPrepare [v 2,v 3,v 6,v 9,v 10,v 13] 14 ) (Stmt.seq (
  .call pPrepare [v 4,v 5,v 6,v 11,v 12,v 13] 14 ) (
  .call pEnumerate [v 8,v 10,v 12,v 13] 0
))))

def time (a b c g : ℕ) : ℕ :=
  LightSortedBands.time a+LightSortedBands.time b+LightSortedBands.time c+
    LightHeaderBands.time (size a g) (size b g) (size c g)+300

def space (work a b c g : ℕ) : ℕ :=
  work+(a+b+c)+LightBandEnumeration.count (size a g) (size b g) (size c g)+
    LightBandEnumeration.width (size a g) (size b g) (size c g)+1

def word (a b c g U : ℕ) : ℕ :=
  a+b+c+g+2+LightBandEnumeration.word (size a g) (size b g) (size c g) U

def depth (a b c g : ℕ) : ℕ :=
  a+b+c+Nat.clog 2 (a+b+c)+
    LightBandEnumeration.width (size a g) (size b g) (size c g)+10

structure Procs (P : Program) (pMain : ℕ) where
  pPrepare : ℕ
  pEnumerate : ℕ
  prepare : LightSortedBands.Procs P pPrepare
  enumerate : LightHeaderBands.Procs P pEnumerate
  main : P[pMain]? = some (body pPrepare pEnumerate)

theorem Procs.meets {pMain srcA srcB srcC av ae bv be cv ce work g U d : ℕ}
    {μ : ℕ → ℤ} {originalA originalB originalC : List ℤ} (R : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrcAB : srcA+originalA.length ≤ srcB) (hsrcBC : srcB+originalB.length ≤ srcC)
    (hsrcCv : srcC+originalC.length ≤ av)
    (hav : av+originalA.length ≤ ae) (hae : ae+2+2*originalA.length ≤ bv)
    (hbv : bv+originalB.length ≤ be) (hbe : be+2+2*originalB.length ≤ cv)
    (hcv : cv+originalC.length ≤ ce) (hce : ce+2+2*originalC.length ≤ work)
    (hspace : space work originalA.length originalB.length originalC.length g ≤ lim.space)
    (hword : (word originalA.length originalB.length originalC.length g U : ℤ) ≤ lim.word)
    (hd : d+depth originalA.length originalB.length originalC.length g ≤ lim.depth)
    (hAread : Seg μ srcA originalA) (hBread : Seg μ srcB originalB) (hCread : Seg μ srcC originalC)
    (hAU : ∀ z ∈ originalA, |z| ≤ (U : ℤ)) (hBU : ∀ z ∈ originalB, |z| ≤ (U : ℤ))
    (hCU : ∀ z ∈ originalC, |z| ≤ (U : ℤ)) :
    Meets lim P pMain d
      [srcA,originalA.length,srcB,originalB.length,srcC,originalC.length,g,av,ae,bv,be,cv,ce,work]
      μ (time originalA.length originalB.length originalC.length g)
      (fun r μ' => Output μ' av ae bv be cv ce work g hg originalA originalB originalC r ∧
        Kept μ μ' srcA) := by
  have hspace' : work+(originalA.length+originalB.length+originalC.length)+
      LightBandEnumeration.count (size originalA.length g) (size originalB.length g) (size originalC.length g)+
      LightBandEnumeration.width (size originalA.length g) (size originalB.length g) (size originalC.length g)+1 ≤
      lim.space := hspace
  have hnormSpaceA : LightSortedBands.space work originalA.length ≤ lim.space := by
    unfold LightSortedBands.space; omega
  have hnormSpaceB : LightSortedBands.space work originalB.length ≤ lim.space := by
    unfold LightSortedBands.space; omega
  have hnormSpaceC : LightSortedBands.space work originalC.length ≤ lim.space := by
    unfold LightSortedBands.space; omega
  have hnormWord (n : ℕ) (hn : n ≤ originalA.length+originalB.length+originalC.length) :
      ((n+g+2 : ℕ) : ℤ) ≤ lim.word := by
    have hh : n+g+2 ≤ word originalA.length originalB.length originalC.length g U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hnormDepth (n : ℕ) (hn : n ≤ originalA.length+originalB.length+originalC.length) :
      (d+1)+n+Nat.clog 2 n+3 ≤ lim.depth := by
    have hlog := Nat.clog_mono_right 2 hn
    unfold depth at hd
    omega
  have hgWord : ((g+2 : ℕ) : ℤ) ≤ lim.word := by simpa using hnormWord 0 (by omega)
  have hdSmall : d+4 ≤ lim.depth := by unfold depth at hd; omega
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.prepare.meets (d := d+1) (src := srcA) (values := av) (endpoints := ae) (work := work) hw hg (by omega) hav (by omega) hnormSpaceA (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hAread) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.prepare.meets (d := d+1) (src := srcA) (values := av) (endpoints := ae) (work := work) hw hg (by omega) hav (by omega) hnormSpaceA (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hAread) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> omega)
      on_goal -1 => (rintro aCount μ₁ ⟨haCount,hPreparedA,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hBread₁ : Seg μ₁ srcB originalB := by
    intro i hi
    rw [hkeep₁ (srcB+i) (by omega) (by omega) (by omega) (by omega)]
    exact hBread i hi
  have hCread₁ : Seg μ₁ srcC originalC := by
    intro i hi
    rw [hkeep₁ (srcC+i) (by omega) (by omega) (by omega) (by omega)]
    exact hCread i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.prepare.meets (d := d+1) (src := srcB) (values := bv) (endpoints := be) (work := work) hw hg (by omega) hbv (by omega) hnormSpaceB (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hBread₁) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.prepare.meets (d := d+1) (src := srcB) (values := bv) (endpoints := be) (work := work) hw hg (by omega) hbv (by omega) hnormSpaceB (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hBread₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> omega)
      on_goal -1 => (rintro bCount μ₂ ⟨hbCount,hPreparedB,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hPreparedA₂ : LightSortedBands.Prepared μ₂ av ae g originalA := by
    apply hPreparedA.transfer
    intro a ha
    apply hkeep₂ a <;> rcases ha with ha | ha <;> omega
  have hCread₂ : Seg μ₂ srcC originalC := by
    intro i hi
    rw [hkeep₂ (srcC+i) (by omega) (by omega) (by omega) (by omega)]
    exact hCread₁ i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((R.prepare.meets (d := d+1) (src := srcC) (values := cv) (endpoints := ce) (work := work) hw hg (by omega) hcv hce hnormSpaceC (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hCread₂) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (R.prepare.meets (d := d+1) (src := srcC) (values := cv) (endpoints := ce) (work := work) hw hg (by omega) hcv hce hnormSpaceC (hnormWord _ (by omega)) (hnormDepth _ (by omega)) hCread₂) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> omega)
      on_goal -1 => (rintro cCount μ₃ ⟨hcCount,hPreparedC,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hPreparedA₃ : LightSortedBands.Prepared μ₃ av ae g originalA := by
    apply hPreparedA₂.transfer
    intro a ha
    apply hkeep₃ a <;> rcases ha with ha | ha <;> omega
  have hPreparedB₃ : LightSortedBands.Prepared μ₃ bv be g originalB := by
    apply hPreparedB.transfer
    intro a ha
    apply hkeep₃ a <;> rcases ha with ha | ha <;> omega
  obtain ⟨A,hsA,hASeg,hALen,hAMem,hAHeader,hACount,hAAt⟩ := hPreparedA₃.family hg
  obtain ⟨B,hsB,hBSeg,hBLen,hBMem,hBHeader,hBCount,hBAt⟩ := hPreparedB₃.family hg
  obtain ⟨C,hsC,hCSeg,hCLen,hCMem,hCHeader,hCCount,hCAt⟩ := hPreparedC.family hg
  let aFamily := family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA)
  let bFamily := family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB)
  let cFamily := family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)
  have hsa : aFamily.size ≤ size originalA.length g := size_mono hALen
  have hsb : bFamily.size ≤ size originalB.length g := size_mono hBLen
  have hsc : cFamily.size ≤ size originalC.length g := size_mono hCLen
  have hsan : aFamily.size ≤ originalA.length := hsa.trans (size_le _ _)
  have hsbn : bFamily.size ≤ originalB.length := hsb.trans (size_le _ _)
  have hscn : cFamily.size ≤ originalC.length := hsc.trans (size_le _ _)
  have hcountBound := LightBandEnumeration.count_mono hsa hsb hsc
  have hwidthBound := LightBandEnumeration.width_mono hsa hsb hsc
  have henumSpace : LightBandEnumeration.space work aFamily.size bFamily.size cFamily.size ≤ lim.space := by
    unfold LightBandEnumeration.space
    omega
  have henumWord : (LightBandEnumeration.word aFamily.size bFamily.size cFamily.size U : ℤ) ≤ lim.word := by
    have hh : LightBandEnumeration.word aFamily.size bFamily.size cFamily.size U ≤
        word originalA.length originalB.length originalC.length g U := by
      unfold word LightBandEnumeration.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have henumDepth : (d+1)+LightBandEnumeration.width aFamily.size bFamily.size cFamily.size+5 ≤ lim.depth := by
    unfold depth at hd
    omega
  have henumTime : LightHeaderBands.time aFamily.size bFamily.size cFamily.size ≤
      LightHeaderBands.time (size originalA.length g) (size originalB.length g) (size originalC.length g) :=
    Nat.add_le_add_right (LightBandEnumeration.time_mono hsa hsb hsc) 100
  have hrepA : Represents μ₃ av ae g hg originalA A hsA :=
    ⟨hASeg,hALen,hAMem,hAHeader,hACount,hAAt⟩
  have hrepB : Represents μ₃ bv be g hg originalB B hsB :=
    ⟨hBSeg,hBLen,hBMem,hBHeader,hBCount,hBAt⟩
  have hrepC : Represents μ₃ cv ce g hg originalC C hsC :=
    ⟨hCSeg,hCLen,hCMem,hCHeader,hCCount,hCAt⟩
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (((R.enumerate.meets (d := d+1) aFamily bFamily cFamily hw (by omega) (by omega) (by omega) henumSpace henumWord henumDepth hrepA.2.2.2 hrepB.2.2.2 hrepC.2.2.2 (LightSortedBands.family_bounded hg hsA hAMem hAU) (LightSortedBands.family_bounded hg hsB hBMem hBU) (LightSortedBands.family_bounded hg hsC hCMem hCU)).mono_time henumTime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ((R.enumerate.meets (d := d+1) aFamily bFamily cFamily hw (by omega) (by omega) (by omega) henumSpace henumWord henumDepth hrepA.2.2.2 hrepB.2.2.2 hrepC.2.2.2 (LightSortedBands.family_bounded hg hsA hAMem hAU) (LightSortedBands.family_bounded hg hsB hBMem hBU) (LightSortedBands.family_bounded hg hsC hCMem hCU)).mono_time henumTime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSortedBands.time, LightNormalize.time, sortTime, LightNormalize.dedupTime] <;> omega)
      on_goal -1 => (rintro result μ₄ ⟨hresult,htable,hkeep₄⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨⟨A,hsA,B,hsB,C,hsC,hresult,
    hrepA.keep hkeep₄ (by omega) (by omega),
    hrepB.keep hkeep₄ (by omega) (by omega),
    hrepC.keep hkeep₄ (by omega) hce,htable⟩,?_⟩
  intro a ha
  change μ₄ a = μ a
  rw [hkeep₄ a (by omega),hkeep₃ a (by omega) (by omega) (by omega) (by omega),
    hkeep₂ a (by omega) (by omega) (by omega) (by omega),
    hkeep₁ a (by omega) (by omega) (by omega) (by omega)]

def program : Program :=
  [body 1 12,
    LightSortedBands.body 2 8,LightNormalize.body 3 7,
    sortBody 3 4 5 6,halfBody,mergeBody,copyBody,LightNormalize.dedupBody 7,
    LightBandPartition.body 9 10 11,LightSmallDivide.body,
    LightBandPartition.lowerBody,LightBandPartition.upperBody,
    LightHeaderBands.body 13,LightBandEnumeration.body 14 15 16,clog2Body,powTableBody,
    LightBandTable.body 17,LightBandTable.rowBody 18,LightBandLookup.body 19,LightBandLookup.searchBody 19]

def program_procs : Procs program 0 where
  pPrepare := 1
  pEnumerate := 12
  prepare := ⟨2,8,9,10,11,⟨3,4,5,6,7,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  enumerate := ⟨13,⟨14,15,16,17,18,19,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  main := rfl

theorem program_meets {srcA srcB srcC av ae bv be cv ce work g U d : ℕ}
    {μ : ℕ → ℤ} {originalA originalB originalC : List ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrcAB : srcA+originalA.length ≤ srcB) (hsrcBC : srcB+originalB.length ≤ srcC)
    (hsrcCv : srcC+originalC.length ≤ av)
    (hav : av+originalA.length ≤ ae) (hae : ae+2+2*originalA.length ≤ bv)
    (hbv : bv+originalB.length ≤ be) (hbe : be+2+2*originalB.length ≤ cv)
    (hcv : cv+originalC.length ≤ ce) (hce : ce+2+2*originalC.length ≤ work)
    (hspace : space work originalA.length originalB.length originalC.length g ≤ lim.space)
    (hword : (word originalA.length originalB.length originalC.length g U : ℤ) ≤ lim.word)
    (hd : d+depth originalA.length originalB.length originalC.length g ≤ lim.depth)
    (hAread : Seg μ srcA originalA) (hBread : Seg μ srcB originalB) (hCread : Seg μ srcC originalC)
    (hAU : ∀ z ∈ originalA, |z| ≤ (U : ℤ)) (hBU : ∀ z ∈ originalB, |z| ≤ (U : ℤ))
    (hCU : ∀ z ∈ originalC, |z| ≤ (U : ℤ)) :
    Meets lim program 0 d
      [srcA,originalA.length,srcB,originalB.length,srcC,originalC.length,g,av,ae,bv,be,cv,ce,work]
      μ (time originalA.length originalB.length originalC.length g)
      (fun r μ' => Output μ' av ae bv be cv ce work g hg originalA originalB originalC r ∧
        Kept μ μ' srcA) :=
  program_procs.meets hw hg hsrcAB hsrcBC hsrcCv hav hae hbv hbe hcv hce hspace hword hd
    hAread hBread hCread hAU hBU hCU

end ThreeSum.LightBandPreprocessing
end

section
/-! unit: Submission.ThreeSum.BandPreprocessingCorrectness (from Submission/Submission/ThreeSum/BandPreprocessingCorrectness.lean) -/

/-!
# Finite bounds and original-value witness coverage for band preprocessing

These corollaries refer to the memory written by the closed twenty-procedure
program. An exact equation between members of the three original classes
produces a positive owner-table cell and three bands containing the values.
-/

namespace ThreeSum.LightBandPreprocessing

open Light ThreeSum.BandPartition

def storedCount (μ : ℕ → ℤ) (header : ℕ) : ℕ := (μ (header+1)).toNat

def InBand (μ : ℕ → ℤ) (header i : ℕ) (z : ℤ) : Prop :=
  μ (header+2+i) ≤ z ∧ z ≤ μ (header+2+(μ header).toNat+i)

/-- An in-range candidate found in one of the actual owner tables. -/
def Candidate (μ : ℕ → ℤ) (ae be ce dst i j k : ℕ) : Prop :=
  i < storedCount μ ae ∧ j < storedCount μ be ∧ k < storedCount μ ce ∧
    (μ (dst+j*storedCount μ ce+k) = (i+1 : ℕ) ∨
      μ (dst+storedCount μ be*storedCount μ ce+i*storedCount μ be+j) = (k+1 : ℕ) ∨
      μ (dst+storedCount μ be*storedCount μ ce+storedCount μ ae*storedCount μ be+
        i*storedCount μ ce+k) = (j+1 : ℕ))

theorem Represents.storedCount_eq {μ : ℕ → ℤ} {values endpoints g : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)}
    (h : Represents μ values endpoints g hg original L hs) :
    storedCount μ endpoints = size L.length g := by
  obtain ⟨_,_,_,_,hc,_⟩ := h
  simp only [storedCount,hc,Int.toNat_natCast]
  rfl

theorem Represents.inBand_iff {μ : ℕ → ℤ} {values endpoints g i : ℕ} {hg : 0 < g}
    {original L : List ℤ} {hs : L.Pairwise (· < ·)} {z : ℤ}
    (h : Represents μ values endpoints g hg original L hs) (hi : i < size L.length g) :
    InBand μ endpoints i z ↔
      L.getD (start g i) 0 ≤ z ∧ z ≤ L.getD (stop L.length g i-1) 0 := by
  obtain ⟨_,_,_,hlen,_,hlo,hhi⟩ := h
  simp only [InBand,hlen,Int.toNat_natCast,hlo i hi,hhi i hi]
  rfl

/-- Every original three-set equation reaches a positive stored candidate.
The conclusion includes the actual memory interval containing each value. -/
theorem Output.covers {μ : ℕ → ℤ} {av ae bv be cv ce dst g : ℕ} {hg : 0 < g}
    {originalA originalB originalC : List ℤ} {r x y z : ℤ}
    (h : Output μ av ae bv be cv ce dst g hg originalA originalB originalC r)
    (hx : x ∈ originalA) (hy : y ∈ originalB) (hz : z ∈ originalC) (heq : x+y=z) :
    ∃ i j k, InBand μ ae i x ∧ InBand μ be j y ∧ InBand μ ce k z ∧
      Candidate μ ae be ce dst i j k := by
  obtain ⟨A,hsA,B,hsB,C,hsC,_,hA,hB,hC,ht⟩ := h
  let aFamily := family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA)
  let bFamily := family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB)
  let cFamily := family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)
  obtain ⟨i,hi,hix,hxi⟩ := LightSortedBands.family_covers hg hsA hA.2.2.1 hx
  obtain ⟨j,hj,hjy,hyj⟩ := LightSortedBands.family_covers hg hsB hB.2.2.1 hy
  obtain ⟨k,hk,hkz,hzk⟩ := LightSortedBands.family_covers hg hsC hC.2.2.1 hz
  change aFamily.lower i ≤ x at hix
  change x ≤ aFamily.upper i at hxi
  change bFamily.lower j ≤ y at hjy
  change y ≤ bFamily.upper j at hyj
  change cFamily.lower k ≤ z at hkz
  change z ≤ cFamily.upper k at hzk
  have hr : BandEnumeration.relevant aFamily bFamily cFamily (⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩) := by
    change aFamily.lower i ≤ cFamily.upper k-bFamily.lower j ∧
      cFamily.lower k-bFamily.upper j ≤ aFamily.upper i
    exact ⟨by omega,by omega⟩
  have hcand := ht.covers (⟨i,hi⟩ : aFamily.Index) (⟨j,hj⟩ : bFamily.Index) (⟨k,hk⟩ : cFamily.Index) hr
  refine ⟨i,j,k,(hA.inBand_iff hi).mpr ⟨hix,hxi⟩,
    (hB.inBand_iff hj).mpr ⟨hjy,hyj⟩,(hC.inBand_iff hk).mpr ⟨hkz,hzk⟩,?_⟩
  unfold Candidate
  rw [hA.storedCount_eq,hB.storedCount_eq,hC.storedCount_eq]
  exact ⟨hi,hj,hk,hcand⟩

theorem Output.count_bound {μ : ℕ → ℤ} {av ae bv be cv ce dst g : ℕ} {hg : 0 < g}
    {originalA originalB originalC : List ℤ} {r : ℤ}
    (h : Output μ av ae bv be cv ce dst g hg originalA originalB originalC r) :
    0 ≤ r ∧ r ≤ (LightBandEnumeration.count (size originalA.length g)
      (size originalB.length g) (size originalC.length g) : ℤ) := by
  obtain ⟨A,hsA,B,hsB,C,hsC,hr,hA,hB,hC,_⟩ := h
  rw [hr]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (LightBandEnumeration.count_mono (size_mono hA.2.1) (size_mono hB.2.1) (size_mono hC.2.1))⟩

theorem time_bound (a b c g : ℕ) :
    time a b c g ≤
      2100*(a+b+c+1)*(Nat.clog 2 (a+b+c)+1)+
      1000*(LightBandEnumeration.count (size a g) (size b g) (size c g)+a+b+c+1)*
        (LightBandEnumeration.width (size a g) (size b g) (size c g)+1)+400 := by
  have hn (n : ℕ) (hn : n ≤ a+b+c) :
      LightSortedBands.time n ≤ 700*(a+b+c+1)*(Nat.clog 2 (a+b+c)+1) := by
    apply (LightSortedBands.time_bound n).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 700 (by omega))
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hn) 1)
  have ha := hn a (by omega)
  have hb := hn b (by omega)
  have hc := hn c (by omega)
  have henum := LightBandEnumeration.time_bound (size a g) (size b g) (size c g)
  have henum' : LightBandEnumeration.time (size a g) (size b g) (size c g) ≤
      1000*(LightBandEnumeration.count (size a g) (size b g) (size c g)+a+b+c+1)*
        (LightBandEnumeration.width (size a g) (size b g) (size c g)+1) := by
    apply henum.trans
    have hsum : size a g+size b g+size c g ≤ a+b+c :=
      Nat.add_le_add (Nat.add_le_add (size_le a g) (size_le b g)) (size_le c g)
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  unfold time LightHeaderBands.time
  nlinarith

theorem count_square_bound (a b c g : ℕ) :
    LightBandEnumeration.count (size a g) (size b g) (size c g) ≤
      3*(size (a+b+c) g)^2 := by
  have h := LightBandEnumeration.count_mono (size_mono (g := g) (show a ≤ a+b+c by omega))
    (size_mono (g := g) (show b ≤ a+b+c by omega)) (size_mono (g := g) (show c ≤ a+b+c by omega))
  convert h using 1 <;> unfold LightBandEnumeration.count <;> ring

theorem program_length : program.length = 20 := by decide

end ThreeSum.LightBandPreprocessing
end

section
/-! unit: Submission.ThreeSum.WeightedModuli (from Submission/Submission/ThreeSum/WeightedModuli.lean) -/

/-!
# Weighted counting with possibly shared prime factors

For prime `p`, simultaneous divisibility by `q` and `p` is tested at `q`
when `p ∣ q`, and at `q*p` otherwise. This executable branch permits one
finite prime pool to supply both contraction and auxiliary tests.
-/

namespace ThreeSum.WeightedModuli

open Finset Arithmetic
open scoped BigOperators

def joint (q p : ℕ) : ℕ := if p ∣ q then q else q * p

theorem joint_le_mul (q p : ℕ) (hp : 1 ≤ p) : joint q p ≤ q * p := by
  unfold joint
  split
  · exact Nat.le_mul_of_pos_right q hp
  · exact le_rfl

theorem joint_positive {q p : ℕ} (hq : 0 < q) (hp : Nat.Prime p) :
    0 < joint q p := by
  unfold joint
  split
  · exact hq
  · exact Nat.mul_pos hq hp.pos

theorem joint_dvd_iff (q p : ℕ) (hp : Nat.Prime p) (z : ℤ) :
    (joint q p : ℤ) ∣ z ↔ (q : ℤ) ∣ z ∧ (p : ℤ) ∣ z := by
  by_cases h : p ∣ q
  · simp only [joint, if_pos h]
    exact ⟨fun hz => ⟨hz, (Int.natCast_dvd_natCast.mpr h).trans hz⟩, fun hz => hz.1⟩
  · simp only [joint, if_neg h, Nat.cast_mul]
    have hc : IsCoprime (q : ℤ) (p : ℤ) :=
      ((hp.coprime_iff_not_dvd.mpr h).symm).isCoprime
    obtain ⟨u, v, huv⟩ := hc
    exact mul_dvd_iff_of_bezout ⟨u, v, huv⟩

theorem weighted_indicator (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    (q : ℕ) (z : ℤ) :
    (if (q : ℤ) ∣ z then missWeight (Auxiliary.moduli C) z else 0) +
      (∑ p ∈ C, dividesIndicator (joint q p) z) =
      C.card * dividesIndicator q z := by
  have hmod : (∑ p ∈ C, dividesIndicator (p : ℤ) z) =
      ∑ p ∈ Auxiliary.moduli C, dividesIndicator p z := by
    rw [Auxiliary.moduli, Finset.sum_image]
    intro a ha b hb heq
    exact Nat.cast_injective heq
  by_cases hq : (q : ℤ) ∣ z
  · have hjoint : (∑ p ∈ C, dividesIndicator (joint q p) z) =
        ∑ p ∈ C, dividesIndicator (p : ℤ) z := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [dividesIndicator, joint_dvd_iff q p (hC p hp), hq]
    rw [if_pos hq, hjoint, hmod]
    simpa [dividesIndicator, hq, Auxiliary.moduli_card] using
      missWeight_add_hits (Auxiliary.moduli C) z
  · have hjoint : (∑ p ∈ C, dividesIndicator (joint q p) z) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [dividesIndicator, joint_dvd_iff q p (hC p hp), hq]
    rw [if_neg hq, hjoint]
    simp [dividesIndicator, hq]

theorem weighted_count_add {ι : Type*} (T : Finset ι) (difference : ι → ℤ)
    (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) (q : ℕ) :
    weightedFalseCount T difference (Auxiliary.moduli C) q +
      (∑ p ∈ C, modCount T difference (joint q p)) =
      C.card * modCount T difference q := by
  unfold weightedFalseCount modCount
  calc
    _ = ∑ i ∈ T, ((if (q : ℤ) ∣ difference i then
        missWeight (Auxiliary.moduli C) (difference i) else 0) +
        ∑ p ∈ C, dividesIndicator (joint q p) (difference i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = ∑ i ∈ T, C.card * dividesIndicator q (difference i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact weighted_indicator C hC q (difference i)
    _ = _ := by rw [Finset.mul_sum]

theorem weighted_count_eq {ι : Type*} (T : Finset ι) (difference : ι → ℤ)
    (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) (q : ℕ) :
    weightedFalseCount T difference (Auxiliary.moduli C) q =
      C.card * modCount T difference q -
        (∑ p ∈ C, modCount T difference (joint q p)) := by
  have h := weighted_count_add T difference C hC q
  omega

end ThreeSum.WeightedModuli
end

section
/-! unit: Submission.ThreeSum.WeightedScore (from Submission/Submission/ThreeSum/WeightedScore.lean) -/

/-!
# Array-order identities for the weighted modular score

The auxiliary primes are read in a fixed array order.  Every partial
correction is at most the initial `s * N_q`, so the corresponding machine
subtractions stay nonnegative.  Shared factors with `q` use `joint`.
-/

namespace ThreeSum.WeightedScore

open Finset Arithmetic ModuloCounts WeightedModuli
open scoped BigOperators

def auxiliarySet (primes : ℕ → ℕ) (s : ℕ) : Finset ℕ :=
  (range s).image primes

def corrections (primes : ℕ → ℕ) (q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, count (joint q (primes j)) nA nB nC a b c

def remaining (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) : ℕ :=
  s * count q nA nB nC a b c - corrections primes q nA nB nC a b c i

def score (primes : ℕ → ℕ) (s q nA nB nC : ℕ) (a b c : ℕ → ℤ) : ℕ :=
  weightedFalseCount (triples nA nB nC) (difference a b c)
    (Auxiliary.moduli (auxiliarySet primes s)) q

theorem count_mono_dvd {q r : ℕ} (h : q ∣ r) (nA nB nC : ℕ)
    (a b c : ℕ → ℤ) : count r nA nB nC a b c ≤ count q nA nB nC a b c := by
  unfold count modCount
  apply sum_le_sum
  intro t ht
  have hdiv : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr h
  unfold dividesIndicator
  by_cases hr : (r : ℤ) ∣ difference a b c t
  · simp [hr, hdiv.trans hr]
  · simp [hr]

theorem base_dvd_joint (q p : ℕ) : q ∣ joint q p := by
  unfold joint
  split
  · exact dvd_refl q
  · exact dvd_mul_right q p

theorem joint_count_le (q p nA nB nC : ℕ) (a b c : ℕ → ℤ) :
    count (joint q p) nA nB nC a b c ≤ count q nA nB nC a b c :=
  count_mono_dvd (base_dvd_joint q p) nA nB nC a b c

@[simp] theorem corrections_zero (primes : ℕ → ℕ) (q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) : corrections primes q nA nB nC a b c 0 = 0 := by
  simp [corrections]

theorem corrections_succ (primes : ℕ → ℕ) (q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) :
    corrections primes q nA nB nC a b c (i+1) =
      corrections primes q nA nB nC a b c i +
        count (joint q (primes i)) nA nB nC a b c := by
  exact sum_range_succ _ _

theorem corrections_le (primes : ℕ → ℕ) (q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) :
    corrections primes q nA nB nC a b c i ≤ i * count q nA nB nC a b c := by
  unfold corrections
  calc
    _ ≤ ∑ _j ∈ range i, count q nA nB nC a b c :=
      sum_le_sum fun j _ => joint_count_le q (primes j) nA nB nC a b c
    _ = _ := by simp

@[simp] theorem remaining_zero (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) :
    remaining primes s q nA nB nC a b c 0 = s * count q nA nB nC a b c := by
  simp [remaining]

theorem remaining_le (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) :
    remaining primes s q nA nB nC a b c i ≤ s * (nA*nB*nC) :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_left s (count_le q nA nB nC a b c))

theorem next_count_le_remaining (primes : ℕ → ℕ) {s q nA nB nC i : ℕ}
    (a b c : ℕ → ℤ) (hi : i < s) :
    count (joint q (primes i)) nA nB nC a b c ≤
      remaining primes s q nA nB nC a b c i := by
  have h := (corrections_le primes q nA nB nC a b c (i+1)).trans
    (Nat.mul_le_mul_right (count q nA nB nC a b c) (by omega : i+1 ≤ s))
  rw [corrections_succ] at h
  unfold remaining
  omega

theorem remaining_succ (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) (i : ℕ) :
    remaining primes s q nA nB nC a b c (i+1) =
      remaining primes s q nA nB nC a b c i -
        count (joint q (primes i)) nA nB nC a b c := by
  unfold remaining
  rw [corrections_succ, Nat.sub_add_eq]

theorem remaining_succ_cast (primes : ℕ → ℕ) {s q nA nB nC i : ℕ}
    (a b c : ℕ → ℤ) (hi : i < s) :
    (remaining primes s q nA nB nC a b c (i+1) : ℤ) =
      (remaining primes s q nA nB nC a b c i : ℤ) -
        (count (joint q (primes i)) nA nB nC a b c : ℤ) := by
  rw [remaining_succ, Nat.cast_sub (next_count_le_remaining primes a b c hi)]

theorem score_eq_remaining (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ)
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j) :
    score primes s q nA nB nC a b c = remaining primes s q nA nB nC a b c s := by
  have hcard : (auxiliarySet primes s).card = s := by
    unfold auxiliarySet
    rw [Finset.card_image_of_injOn]
    · exact card_range s
    · intro i hi j hj heq
      exact hinj i (mem_range.mp hi) j (mem_range.mp hj) heq
  have hpr : ∀ p ∈ auxiliarySet primes s, Nat.Prime p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hprime i (mem_range.mp hi)
  have hsum : (∑ p ∈ auxiliarySet primes s,
      modCount (triples nA nB nC) (difference a b c) (joint q p)) =
      corrections primes q nA nB nC a b c s := by
    unfold auxiliarySet corrections count
    rw [sum_image]
    intro i hi j hj heq
    exact hinj i (mem_range.mp hi) j (mem_range.mp hj) heq
  unfold score
  rw [weighted_count_eq _ _ _ hpr q, hcard, hsum]
  rfl

theorem count_congr {q nA nB nC : ℕ} {a a' b b' c c' : ℕ → ℤ}
    (ha : ∀ i < nA, a i = a' i) (hb : ∀ i < nB, b i = b' i)
    (hc : ∀ i < nC, c i = c' i) :
    count q nA nB nC a b c = count q nA nB nC a' b' c' := by
  unfold count modCount
  apply sum_congr rfl
  intro t ht
  simp only [triples, mem_product, mem_range] at ht
  simp only [difference, ha _ ht.1, hb _ ht.2.1, hc _ ht.2.2]

end ThreeSum.WeightedScore
end

section
/-! unit: Submission.ThreeSum.LightWeightedScore (from Submission/Submission/ThreeSum/LightWeightedScore.lean) -/

/-!
# Executing the weighted modular score

The joint-modulus helper uses the verified division-free remainder routine.
The score loop computes a base count, then visits the auxiliary-prime array
once.  All calls reuse the same scratch region and preserve the original
arrays.  Its intermediate scores are proved nonnegative.

The generic loop theorem exposes the modular-counting execution contract.
The concrete wrapper instantiates that contract with the checked fixed
modular-counting program; no counting operation is added to the machine.
-/

namespace ThreeSum.LightWeightedScore

open Light WeightedModuli WeightedScore LightResidues

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Arguments: positive base modulus, positive auxiliary modulus, scratch. -/
def jointBody (pEmod : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEmod [v 0, v 1, v 2] 3 ) (
  .ite ((Cond.eq (v 3 ) ( k 0))) .skip (.set 0 ((Expr.op Op.mul (v 0 ) ( v 1))))
))

def jointTime (maxMod : ℕ) : ℕ := residueBudget maxMod + 40

theorem joint_meets {pJoint pEmod : ℕ}
    (hjoint : P[pJoint]? = some (jointBody pEmod))
    (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {q p maxMod free : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hq : 0 < q) (hp : 0 < p) (hmax : q*p ≤ maxMod)
    (hspace : free + (Nat.log 2 (maxMod+1)+2) ≤ lim.space)
    (hword : (8*maxMod+16 : ℕ) ≤ lim.word) :
    Meets lim P pJoint d [q,p,free] μ (jointTime maxMod)
      fun r μ' => r = (joint q p : ℤ) ∧ Kept μ μ' free := by
  have hqmax : q ≤ maxMod := (Nat.le_mul_of_pos_right q hp).trans hmax
  have hpmax : p ≤ maxMod := (Nat.le_mul_of_pos_left p hq).trans hmax
  have hpre : Emod.Pre lim p maxMod free := ⟨hp, hw, by
    have hpZ : (p : ℤ) ≤ maxMod := by exact_mod_cast hpmax
    have hwZ : (8*(maxMod : ℤ)+16) ≤ lim.word := by exact_mod_cast hword
    omega, hspace⟩
  have hx : |(q : ℤ)| ≤ (maxMod : ℤ) := by simpa using (Int.ofNat_le.mpr hqmax)
  have ht := emodTime_le (p := p) hx
  simp only [Int.natAbs_natCast] at ht
  unfold emodTime residueBudget at ht
  have hlog : Nat.log 2 (1+maxMod) = Nat.log 2 (maxMod+1) := by rw [Nat.add_comm]
  have hmulZ : (q : ℤ)*(p : ℤ) ≤ lim.word := by
    have hh : ((q*p : ℕ) : ℤ) ≤ (maxMod : ℤ) := by exact_mod_cast hmax
    have hwZ : (8*(maxMod : ℤ)+16) ≤ lim.word := by exact_mod_cast hword
    push_cast at hh
    omega
  apply Meets.of_body hjoint
  unfold jointBody jointTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := (q : ℤ)) hem hpre hx) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := (q : ℤ)) hem hpre hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, residueBudget] <;> omega)
      on_goal -1 => (rintro result μ₁ ⟨hresult,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
  subst result
  refine Ends.iteLast (fun hz => ?_) (fun hnz => ?_) (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [residueBudget] <;> first | omega | (ring_nf; omega))))
  · have hdiv : p ∣ q := by
      have hh : (q : ℤ) % (p : ℤ) = 0 := by simpa using hz
      exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hh)
    apply Ends.skip
    exact ⟨by simp [joint,hdiv],hkeep⟩
  · have hnot : ¬ p ∣ q := by
      intro hh
      apply hnz
      have he : (q : ℤ) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hh)
      simpa using he
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (q*p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jointTime, residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [jointTime, residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, jointTime, residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [joint,hnot],hkeep⟩

/-- Arguments: A, B, C, their lengths, base modulus, maximum array length,
auxiliary-prime array, number of primes, and scratch.
Locals 11 and 12 hold the base count and remaining score; 13 is the loop
counter, and 14 and 15 hold the joint modulus and its count. -/
def body (pCount pJoint : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCount [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 10] 11 ) (Stmt.seq (
  .set 12 ((Expr.op Op.mul (v 9 ) ( v 11))) ) (Stmt.seq (
  .for 13 (v 9) (
    (Stmt.seq (
    .call pJoint [v 6,M ((Expr.op Op.add (v 8 ) ( v 13))),v 10] 14 ) (Stmt.seq (
    .call pCount [v 0,v 1,v 2,v 3,v 4,v 5,v 14,v 7,v 10] 15 ) (
    .set 12 ((Expr.op Op.sub (v 12 ) ( v 15))))))) ) (
  .set 0 (v 12)
))))

def time (countTime s maxMod : ℕ) : ℕ :=
  countTime + s*(countTime+jointTime maxMod+100)+100

def Inv (μ : ℕ → ℤ) (primes : ℕ → ℕ)
    (a b c nA nB nC q N aux s free : ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (jval cval : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [(a : ℤ),b,c,nA,nB,nC,q,N,aux,s,free,
      ModuloCounts.count q nA nB nC (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)),
      remaining primes s q nA nB nC (fun j => μ (a+j)) (fun j => μ (b+j))
        (fun j => μ (c+j)) i,i,jval,cval],ν⟩ ∧ Kept μ ν free

theorem meets_of_count_backend {pMain pCount pJoint pEmod : ℕ}
    (hmain : P[pMain]? = some (body pCount pJoint))
    (hjoint : P[pJoint]? = some (jointBody pEmod))
    (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {a b c nA nB nC q N aux s free maxMod countTime : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free) (hN : N ≤ lim.space)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space)
    (hword : ((s+1)*N^3+8*maxMod+16 : ℕ) ≤ lim.word)
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod)
    (hcount : ∀ (ν : ℕ → ℤ) (p : ℕ), Kept μ ν free → 0 < p → p ≤ maxMod →
      Meets lim P pCount (d+1) [a,b,c,nA,nB,nC,p,N,free] ν countTime
        (fun r ν' => r = (ModuloCounts.count p nA nB nC
          (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept ν ν' free)) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,q,N,aux,s,free] μ (time countTime s maxMod)
      fun r μ' => r = (score primes s q nA nB nC
        (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept μ μ' free := by
  let A := fun j => μ (a+j)
  let B := fun j => μ (b+j)
  let C := fun j => μ (c+j)
  let base := ModuloCounts.count q nA nB nC A B C
  have hprodN : nA*nB*nC ≤ N^3 := by
    calc
      _ ≤ N*N*N := Nat.mul_le_mul (Nat.mul_le_mul hnA hnB) hnC
      _ = _ := by ring
  have hbase : base ≤ N^3 := (ModuloCounts.count_le q nA nB nC A B C).trans hprodN
  have hbound (i : ℕ) : remaining primes s q nA nB nC A B C i ≤ s*N^3 :=
    (remaining_le primes s q nA nB nC A B C i).trans (Nat.mul_le_mul_left s hprodN)
  have hbaseZ : (base : ℤ) ≤ lim.word := by
    have hm : N^3 ≤ (s+1)*N^3+8*maxMod+16 := by nlinarith
    exact (Int.ofNat_le.mpr (hbase.trans hm)).trans hword
  have hscoreZ (i : ℕ) : (remaining primes s q nA nB nC A B C i : ℤ) ≤ lim.word := by
    have hm : s*N^3 ≤ (s+1)*N^3+8*maxMod+16 := by nlinarith
    exact (Int.ofNat_le.mpr ((hbound i).trans hm)).trans hword
  have hinitZ : ((s*base : ℕ) : ℤ) ≤ lim.word := by
    simpa only [remaining_zero] using hscoreZ 0
  have hinitNonneg : (0 : ℤ) ≤ (s : ℤ) * (base : ℤ) := by positivity
  dsimp [base,A,B,C] at hinitZ hinitNonneg
  have hjword : (8*maxMod+16 : ℕ) ≤ lim.word := by
    have hh : 8*maxMod+16 ≤ (s+1)*N^3+8*maxMod+16 := by omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hNword : (N : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hN).trans hw
  have hmodword : (maxMod : ℤ) ≤ lim.word := by
    have hwZ : (8*(maxMod : ℤ)+16) ≤ lim.word := by exact_mod_cast hjword
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcount μ q (fun _ _ => rfl) hq hqmax) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcount μ q (fun _ _ => rfl) hq hqmax) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, C, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [A, B, C, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, A, B, C, base] <;> omega)
      on_goal -1 => (rintro res μ₀ ⟨hres,hkept₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hres' : res = (base : ℤ) := hres
  subst res
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (s*base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, C, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [A, B, C, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, A, B, C, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := s*(countTime+jointTime maxMod+100)+20)
    (Q := Inv μ primes a b c nA nB nC q N aux s free s)
    (Inv μ primes a b c nA nB nC q N aux s free) s
    (countTime+jointTime maxMod+80) ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · refine ⟨0,0,μ₀,?_,hkept₀⟩
    simp only [Inv,remaining_zero,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ₀⟩ : State)) (frame_append_zeros _ 2).symm
  · rintro i _ hi _ ⟨jval,cval,ν,rfl,hkept⟩
    have hp := (hprime i hi).pos
    have hpmax : primes i ≤ maxMod :=
      (Nat.le_mul_of_pos_left (primes i) hq).trans (hproduct i hi)
    have hpword : (primes i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hpmax).trans hmodword
    have hreadν : ν (aux+i) = (primes i : ℤ) := (hkept _ (by omega)).trans (hread i hi)
    have hnext := next_count_le_remaining (q := q) (nA := nA) (nB := nB) (nC := nC)
      primes A B C hi
    have hremaincast := remaining_succ_cast (q := q) (nA := nA) (nB := nB) (nC := nC)
      primes A B C hi
    have hscoreNext := hscoreZ (i+1)
    have hscoreNow := hscoreZ i
    dsimp [A,B,C] at hnext hremaincast hscoreNext hscoreNow
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((joint_meets (d := d+1) (q := q) (p := primes i) hjoint hem hw (by omega) hq hp (hproduct i hi) hspace hjword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (joint_meets (d := d+1) (q := q) (p := primes i) hjoint hem hw (by omega) hq hp (hproduct i hi) hspace hjword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadν, A, B, C, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadν, A, B, C, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadν, A, B, C, base] <;> omega)
      on_goal -1 => (rintro jres ν₁ ⟨hjres,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst jres
    have hkept₁ : Kept μ ν₁ free := fun j hj => (hkeep₁ j hj).trans (hkept j hj)
    have hjpos := joint_positive hq (hprime i hi)
    have hjmax := (joint_le_mul q (primes i) hp).trans (hproduct i hi)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcount ν₁ (joint q (primes i)) hkept₁ hjpos hjmax) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcount ν₁ (joint q (primes i)) hkept₁ hjpos hjmax) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, C, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [A, B, C, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, A, B, C, base] <;> omega)
      on_goal -1 => (rintro cres ν₂ ⟨hcres,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
    subst cres
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (remaining primes s q nA nB nC A B C (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, C, base, hremaincast, ]; first | omega | (ring_nf; omega)) | omega | (simp [A, B, C, base, hremaincast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, A, B, C, base, hremaincast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp, (joint q (primes i) : ℤ),
      (ModuloCounts.count (joint q (primes i)) nA nB nC A B C : ℤ),ν₂,?_,?_⟩
    · simp [Inv,update_frame_setLocal,A,B,C,base]
    · intro j hj
      exact (hkeep₂ j hj).trans (hkept₁ j hj)
  · intro σ _ hI
    exact hI
  · rintro i _ hi _ ⟨jval,cval,ν,rfl,hkept⟩
    simp
  · rintro σ ⟨jval,cval,ν,rfl,hkept⟩
    have hsc := hscoreZ s
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (remaining primes s q nA nB nC A B C s) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, C, base, ]; first | omega | (ring_nf; omega)) | omega | (simp [A, B, C, base] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, A, B, C, base] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by rw [score_eq_remaining primes s q nA nB nC A B C hprime hinj]; simp,hkept⟩

/-- Time for the score with the actual modular-counting implementation. -/
def runtimeTime (maxMod nA nB nC s U : ℕ) : ℕ :=
  time (LightModuloCounts.time maxMod nA nB nC U) s maxMod

/-- Both helpers reuse the same scratch region, so their reservations take a
maximum. No scratch allocation is multiplied by the number of primes. -/
def space (free maxMod N U : ℕ) : ℕ :=
  max (LightModuloCounts.space free maxMod N U)
    (free + (Nat.log 2 (maxMod+1)+2))

def word (maxMod N s U : ℕ) : ℕ :=
  LightModuloCounts.word maxMod N U + (s+1)*N^3 + 8*maxMod + 16

/-- Syntax-only closure for a weighted-score procedure and its concrete
modular-counting, joint-modulus, and arithmetic procedures. -/
structure Procs (P : Program) (pMain : ℕ) where
  pCount : ℕ
  pJoint : ℕ
  count : LightModuloCounts.Procs P pCount
  main : P[pMain]? = some (body pCount pJoint)
  joint : P[pJoint]? = some (jointBody count.pEmod)

/-- Execute the weighted score on the original signed input arrays. Every
counting premise is discharged by the fixed counting notation in `C.count`.
The preserved prefix includes the original arrays and the auxiliary primes. -/
theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {a b c nA nB nC q N aux s free maxMod U : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free maxMod N U ≤ lim.space)
    (hword : (word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+4 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod) :
    Meets lim P pMain d [a,b,c,nA,nB,nC,q,N,aux,s,free] μ
      (runtimeTime maxMod nA nB nC s U)
      (fun r μ' => r = (score primes s q nA nB nC
        (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept μ μ' free) := by
  have hcountSpace : LightModuloCounts.space free maxMod N U ≤ lim.space :=
    (Nat.le_max_left _ _).trans hspace
  have hjointSpace : free+(Nat.log 2 (maxMod+1)+2) ≤ lim.space :=
    (Nat.le_max_right _ _).trans hspace
  have hN : N ≤ lim.space := by
    unfold LightModuloCounts.space at hcountSpace
    omega
  have hcountWord : (LightModuloCounts.word maxMod N U : ℤ) ≤ lim.word := by
    have hh : LightModuloCounts.word maxMod N U ≤ word maxMod N s U := by
      unfold word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hscoreWord : ((s+1)*N^3+8*maxMod+16 : ℕ) ≤ lim.word := by
    have hh : (s+1)*N^3+8*maxMod+16 ≤ word maxMod N s U := by
      unfold word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  apply meets_of_count_backend C.main C.joint C.count.emod primes hw (by omega)
    hq hqmax ha hb hc haux hN hnA hnB hnC hjointSpace hscoreWord
    hread hprime hinj hproduct
  intro ν p hkept hp hpmax
  have hAν : ∀ i < nA, |ν (a+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hkept _ (by omega)]
    exact hA i hi
  have hBν : ∀ i < nB, |ν (b+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hkept _ (by omega)]
    exact hB i hi
  have hCν : ∀ i < nC, |ν (c+i)| ≤ (U : ℤ) := by
    intro i hi
    rw [hkept _ (by omega)]
    exact hC i hi
  apply (ModuloRuntime.meets_bounded (d := d+1) C.count hw hp hpmax ha hb hc
    hnA hnB hnC hcountSpace hcountWord (by omega) hAν hBν hCν).mono le_rfl
  intro r ν' ⟨hr,hkeep⟩
  refine ⟨hr.trans ?_,hkeep⟩
  congr 1
  exact WeightedScore.count_congr (fun i hi => hkept _ (by omega))
    (fun i hi => hkept _ (by omega)) (fun i hi => hkept _ (by omega))

/-- A fixed fourteen-procedure program. All recursive and nonrecursive calls
refer to members of this list; no modular-counting oracle is assumed. -/
def program : Program :=
  [body 2 1, jointBody 6, LightModuloCounts.body 3 4 8 5 13,
    LightCapacity.body, LightResidueHistogram.body 5 7, residuesBody 6,
    emodBody, LightHistogram.histogramBody 12, LightCyclic.body 9 11,
    LightKaratsuba.body 9 10 11 12, halfBody, LightArray.linearBody, fillBody,
    LightLookupSum.body]

def program_count_procs : LightModuloCounts.Procs program 2 where
  pCapacity := 3
  pHist := 4
  pCyclic := 8
  pResidues := 5
  pEmod := 6
  pHistogram := 7
  pMultiply := 9
  pHalf := 10
  pLinear := 11
  pFill := 12
  pLookup := 13
  main := rfl
  capacity := rfl
  hist := rfl
  residues := rfl
  emod := rfl
  histogram := rfl
  cyclic := rfl
  multiply := ⟨rfl,rfl,rfl,rfl⟩
  lookup := rfl

def program_procs : Procs program 0 where
  pCount := 2
  pJoint := 1
  count := program_count_procs
  main := rfl
  joint := rfl

theorem program_meets
    {μ : ℕ → ℤ} {a b c nA nB nC q N aux s free maxMod U : ℕ}
    (primes : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hq : 0 < q) (hqmax : q ≤ maxMod)
    (ha : a+nA ≤ free) (hb : b+nB ≤ free) (hc : c+nC ≤ free)
    (haux : aux+s ≤ free)
    (hnA : nA ≤ N) (hnB : nB ≤ N) (hnC : nC ≤ N)
    (hspace : space free maxMod N U ≤ lim.space)
    (hword : (word maxMod N s U : ℤ) ≤ lim.word)
    (hd : d+Nat.clog 2 maxMod+4 ≤ lim.depth)
    (hA : ∀ i < nA, |μ (a+i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b+i)| ≤ (U : ℤ))
    (hC : ∀ i < nC, |μ (c+i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux+i) = (primes i : ℤ))
    (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j)
    (hproduct : ∀ i < s, q*primes i ≤ maxMod) :
    Meets lim program 0 d [a,b,c,nA,nB,nC,q,N,aux,s,free] μ
      (runtimeTime maxMod nA nB nC s U)
      (fun r μ' => r = (score primes s q nA nB nC
        (fun j => μ (a+j)) (fun j => μ (b+j)) (fun j => μ (c+j)) : ℤ) ∧
          Kept μ μ' free) :=
  program_procs.meets primes hw hq hqmax ha hb hc haux hnA hnB hnC hspace hword hd
    hA hB hC hread hprime hinj hproduct

end ThreeSum.LightWeightedScore
end


