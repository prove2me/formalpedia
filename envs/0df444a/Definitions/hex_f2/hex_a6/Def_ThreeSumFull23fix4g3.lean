-- Prove2me | Definitions.hex_f2.hex_a6.Def_ThreeSumFull23fix4g3
-- name    : ThreeSumFull23fix4g3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:05:51.000312+00:00
-- url     : https://prove2.me/theorems/f2a60a2a-f565-5114-9e62-74ab3a0ede61
-- title:
--   ThreeSumFull23fix4g3
-- statement:
--   ThreeSumFull23fix4g3 is the next chunk after ThreeSumFull23fix4g2 in the three-sum development. Its sole first import is the published SERVER module Definitions.Def_ThreeSumFull23fix4g2 (PUBLISHED run524 2nd poll, job e070e695-2dc7-47a0-a089-09e318ea4975, theorem_id 3581e2b6-5010-5e29-8e25-9514d944aa86, server sha 0176420a == posted; server name ThreeSumFull23fix4g2 == staged L1 exactly, no repoint). set_option maxHeartbeats 3000000 removed-first at staging per metadata (removal-first evidence); maxRecDepth absent in g3 slice. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom and word notation absent); gate524 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4g3 WALL 8.99s <=180s peakRSS 7202884KiB pinned v4.33.1 shared-cache threesum sandbox (wave6/threesum/sandbox; sandbox byte-identical asserted; sandbox-clear 0s cwd-scoped /proc exe-filtered), FULL64 recomputed fresh == metadata handoffs/three-sum-23fix4g3-successor/metadata.json (1267ad8e).

import Definitions.hex_35.hex_81.Def_ThreeSumFull23fix4g2

import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightExtensionMultiplyTable (from Submission/Submission/ThreeSum/LightExtensionMultiplyTable.lean) -/

noncomputable section
namespace ThreeSum.LightExtensionMultiplyTable
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q
open Light

/-- q,context,p,dimension,powers,left,right,table. -/
def body (pCell pDigit pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .set 8 ((Expr.op Op.mul (v 0 ) ( v 0))) ) (
  .for 9 (v 8) (
    (Stmt.seq (
    .call pDivide [v 9,v 0] 10 ) (Stmt.seq (
    .call pDigit [v 9,k 1,v 0] 11 ) (Stmt.seq (
    .call pCell [v 10,v 11,v 1,v 2,v 3,v 4,v 5,v 6,v 0] 12 ) (
    .store ((Expr.op Op.add (v 7 ) ( v 9))) (v 12))))))
))

def time (q T : ℕ) : ℕ := q*q*(T+60*(q*q)+400)+30

def word (q ctx p dim powers a b : ℕ) : ℕ :=
  30*(q*q+q+p+dim+10)

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pCell pDigit pDivide q ctx p dim powers a b table T : ℕ}
    (hp : P[proc]?=some (body pCell pDigit pDivide))
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (mul : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth+1 < lim.depth)
    (hq : 0 < q) (hspace : table+q*q ≤ lim.space)
    (hctxSpace : ctx ≤ lim.space) (hpowersSpace : powers ≤ lim.space)
    (haSpace : a ≤ lim.space) (hbSpace : b ≤ lim.space)
    (hword : (word q ctx p dim powers a b : ℤ) ≤ lim.word)
    (hmul : ∀ x < q, ∀ y < q, mul x y < q)
    (hcell : ∀ x < q, ∀ y < q, ∀ ν, Kept μ ν table →
      Meets lim P pCell (depth+1) [x,y,ctx,p,dim,powers,a,b,q] ν T
        (fun z ξ => z=(mul x y : ℤ) ∧ Kept ν ξ (table+q*q))) :
    Meets lim P proc depth [q,ctx,p,dim,powers,a,b,table] μ (time q T)
      (fun _ ν => (∀ x < q, ∀ y < q, ν (table+x*q+y)=(mul x y : ℤ)) ∧
        Kept μ ν table) := by
  have hb (z : ℕ) (hz : z ≤ word q ctx p dim powers a b) : (z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hctxWord := (Int.ofNat_le.mpr hctxSpace).trans hw
  have hpowersWord := (Int.ofNat_le.mpr hpowersSpace).trans hw
  have haWord := (Int.ofNat_le.mpr haSpace).trans hw
  have hbWord := (Int.ofNat_le.mpr hbSpace).trans hw
  have hqWord := hb q (by unfold word; omega)
  have hQQWord := hb (q*q) (by unfold word; omega)
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (q*q : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.for (fun i σ => ∃ X Y Z ν,
      σ=⟨frame [q,ctx,p,dim,powers,a,b,table,q*q,i,X,Y,Z],ν⟩ ∧
      (∀ j < i, ν (table+j)=(mul (j/q) (j%q) : ℤ)) ∧ Kept μ ν table)
    (q*q) (T+60*(q*q)+390) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,0,0,μ,?_,?_,SameOn.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 3).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨oldX,oldY,oldZ,ν,rfl,written,kept⟩
    have hx : i/q < q := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
    have hy : i%q < q := Nat.mod_lt _ hq
    have hquotient : i/q ≤ i := Nat.div_le_self i q
    have hquotientInt : (i : ℤ)/(q : ℤ) ≤ (i : ℤ) := by exact_mod_cast hquotient
    have hiWord := hb i (by unfold word; omega)
    have hdivWord := hb (i+q+2) (by unfold word; omega)
    have hdigitWord : (LightRadixDigit.word i 1 q : ℤ) ≤ lim.word := by
      apply hb; unfold LightRadixDigit.word word; omega
    have hmulWord : (mul (i/q) (i%q) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hmul _ hx _ hy).le).trans hqWord
    have haddrWord : ((table+i : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (show table+i ≤ lim.space by omega)).trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := depth+1) (a := i) (b := q) hdivide ν hdivWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := depth+1) (a := i) (b := q) hdivide ν hdivWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> omega)
      on_goal -1 => (rintro X ν₁ ⟨hX,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν₁; subst X
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightRadixDigit.meets (d := depth+1) (k := i) (b := 1) (p := q) hdigit hdivide ν (by omega) hdigitWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightRadixDigit.meets (d := depth+1) (k := i) (b := 1) (p := q) hdigit hdivide ν (by omega) hdigitWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> omega)
      on_goal -1 => (rintro Y ν₂ ⟨hY,hν₂⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν₂
    have hY' : Y=((i%q : ℕ) : ℤ) := by simpa using hY
    subst Y
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hcell _ hx _ hy ν kept) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hcell _ hx _ hy ν kept) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> omega)
      on_goal -1 => (rintro Z ξ ⟨hZ,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    subst Z
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (table+i) (mul (i/q) (i%q)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time, LightRadixDigit.time, pow_two, Nat.mul_assoc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(i/q : ℕ),(i%q : ℕ),(mul (i/q) (i%q) : ℕ),
      Function.update ξ (table+i) (mul (i/q) (i%q)),by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),hkeep _ (by omega),written j hj]
      · simp
    · intro c hc
      rw [Function.update_of_ne (by omega),hkeep c (by omega),kept c hc]
  case done =>
    rintro _ _ ⟨X,Y,Z,ν,rfl,written,kept⟩
    refine ⟨?_,kept⟩
    intro x hx y hy
    have hj : x*q+y < q*q := by nlinarith
    have hx' : (x*q+y)/q=x := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hy,Nat.zero_add]
    have hy' : (x*q+y)%q=y := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hy]
    simpa [hx',hy',Nat.add_assoc] using written (x*q+y) hj
  case bound => rintro i _ _ _ ⟨X,Y,Z,ν,rfl,_,_⟩; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

/-- Every scalar multiplication is the concrete exhaustive quotient search. -/
def program : Program := LightExtensionMultiplyCell.program++[body 13 2 3]

theorem program_meets {ctx q table depth : ℕ}
    (C : LightExtensionQuotientPredicate.Layout) (μ : ℕ → ℤ)
    (f : ℕ → ℕ) (mul : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth+8 < lim.depth)
    (hp : 1 < C.p) (hq : 0 < q)
    (H : Seg μ ctx (LightExtensionQuotientPredicate.header C))
    (hctx : ctx+10 ≤ table) (hpow : C.powers+(2*C.dim+1) ≤ table)
    (hmod : C.modulus+(C.dim+1) ≤ table)
    (htable : table+q*q ≤ C.a) (hab : C.a+C.dim ≤ C.b) (hbh : C.b+C.dim ≤ C.h)
    (hh : C.h+C.dim ≤ C.remainder) (hr : C.remainder+2*C.dim ≤ C.productWork)
    (hprod : C.productWork+2*C.dim ≤ C.sumWork)
    (hspace : C.sumWork+2*C.dim ≤ lim.space)
    (hpowRead : ∀ i ≤ 2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i < C.dim+1, μ (C.modulus+i)=(f i : ℤ))
    (hfBound : ∀ i < C.dim+1, f i < C.p)
    (hword : (word q ctx C.p C.dim C.powers C.a C.b : ℤ) ≤ lim.word)
    (hcellWord : (LightExtensionMultiplyCell.word C q ctx : ℤ) ≤ lim.word)
    (hmul : ∀ x < q, ∀ y < q, mul x y < q)
    (hspec : ∀ a < q, ∀ b < q,
      let z := LightPairSearch.first (LightPairSearch.goodCode q
        (LightExtensionQuotientSearch.good C (LightExtensionQuotientPredicate.digits C.p a)
          (LightExtensionQuotientPredicate.digits C.p b) f)) (q*q)
      0 < z ∧ z ≤ q*q ∧ (z-1)%q=mul a b) :
    Meets lim program 14 depth [q,ctx,C.p,C.dim,C.powers,C.a,C.b,table] μ
      (time q (LightExtensionMultiplyCell.time C q))
      (fun _ ν => (∀ x < q, ∀ y < q, ν (table+x*q+y)=(mul x y : ℤ)) ∧
        Kept μ ν table) := by
  apply meets rfl rfl rfl μ mul hw (by omega) hq (by omega)
    (by omega) (by omega) (by omega) (by omega) hword hmul
  intro x hx y hy ν hν
  have Hν := LightExtensionQuotientPredicate.header_kept H hctx hν
  have hpν (i : ℕ) (hi : i ≤ 2*C.dim) :=
    (hν _ (by omega)).trans (hpowRead i hi)
  have hfν (i : ℕ) (hi : i < C.dim+1) :=
    (hν _ (by omega)).trans (hfRead i hi)
  have hc := (LightExtensionMultiplyCell.program_meets C ν f mul hw (by omega) hp hq hx hy
    Hν (by omega) (by omega) (by omega) hab hbh hh hr hprod hspace hpν hfν hfBound hcellWord hspec).append
      [body 13 2 3]
  apply hc.mono (by rfl)
  rintro z ξ ⟨hz,hkeep⟩
  exact ⟨hz,fun a ha => hkeep a (by omega)⟩

end ThreeSum.LightExtensionMultiplyTable
end


