-- Prove2me | Definitions.hex_49.hex_39.Def_ThreeSumFull21fix4t6a
-- name    : ThreeSumFull21fix4t6a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:59:07.821478+00:00
-- url     : https://prove2.me/theorems/49398e09-4f2a-594a-b722-057fce609163
-- title:
--   ThreeSumFull21fix4t6a
-- statement:
--   ThreeSumFull21fix4t6a is the next chunk of the three-sum full development, importing only the published server module ThreeSumFull21fix4t5c together with Mathlib. It continues the canonical body covering finite moment zero detection and the light finite and argument tables, forming the successor stage after ThreeSumFull21fix4t5c in the staged chain toward the final three-sum result. $$\\mathrm{moment}(v,w,k)=\\sum_s w_s v_s^{k}$$ The Hankel determinant of these moments detects the support size of a finitely supported measure, which underlies the light tables used later in the target argument. Formalization Note: this is a Definitions-chunk submission in the staged ThreeSumFull chain; its sole predecessor import is the published SERVER module Def_ThreeSumFull21fix4t5c.

import Definitions.hex_95.hex_18.Def_ThreeSumFull21fix4t5c
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.FiniteMomentZeroDetector (from Submission/Submission/ThreeSum/FiniteMomentZeroDetector.lean) -/

/-!
# Exact integer moment detection at bounded distinct support

All determinants are ordinary integer determinants.  The largest nonsingular
leading Hankel matrix identifies the number of distinct modes.  Multiplying
the physical measure by `(mode-target)^2` then detects whether the target is
one of those modes; no rational elimination or polynomial root recovery is
needed.  Runtime construction of these fixed-size determinants is separate.
-/

namespace ThreeSum.FiniteMomentZeroDetector

open Matrix Finset
open scoped BigOperators

set_option maxHeartbeats 2000000

def moment {t : ℕ} (v w : Fin t → ℤ) (k : ℕ) : ℤ :=
  ∑ s, w s * v s^k

def hankel {t : ℕ} (v w : Fin t → ℤ) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => moment v w (i.val+j.val)

def powerTable {t : ℕ} (v : Fin t → ℤ) (d : ℕ) : Matrix (Fin t) (Fin d) ℤ :=
  fun s i => v s^i.val

theorem hankel_factor {t : ℕ} (v w : Fin t → ℤ) (d : ℕ) :
    hankel v w d=(powerTable v d)ᵀ * diagonal w * powerTable v d := by
  ext i j
  change (∑ s, w s * v s^(i.val+j.val))=
    ∑ s, (((powerTable v d)ᵀ * diagonal w) i s) * powerTable v d s j
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,powerTable]
  apply Finset.sum_congr rfl
  intro s hs
  rw [pow_add]
  ring

theorem det_hankel_formula {t : ℕ} (v w : Fin t → ℤ) :
    (hankel v w t).det=(vandermonde v).det^2 * ∏ s, w s := by
  rw [hankel_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  change (vandermonde v).det*(∏ s,w s)*(vandermonde v).det=_
  ring

theorem det_hankel_support_ne_zero {t : ℕ} (v w : Fin t → ℤ)
    (hv : Function.Injective v) (hw : ∀ s, w s≠0) :
    (hankel v w t).det≠0 := by
  rw [det_hankel_formula]
  exact mul_ne_zero (pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
    (Finset.prod_ne_zero_iff.mpr (fun s hs => hw s))

theorem det_hankel_eq_zero_of_support_lt {t d : ℕ} (v w : Fin t → ℤ) (ht : t<d) :
    (hankel v w d).det=0 := by
  by_contra hdet
  have hr := Matrix.rank_of_det_ne_zero hdet
  have hb : (hankel v w d).rank≤t := by
    rw [hankel_factor]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))
  simp only [Fintype.card_fin] at hr
  omega

/-- Any largest nonzero leading determinant has the actual support size.
This also handles the empty measure, since the dimension-zero determinant
is one. -/
theorem support_of_largest_nonzero {t h d : ℕ} (v w : Fin t → ℤ)
    (hv : Function.Injective v) (hw : ∀ s, w s≠0) (hth : t≤h)
    (_hdh : d≤h) (hd : (hankel v w d).det≠0)
    (hmax : ∀ k≤h, (hankel v w k).det≠0 → k≤d) : d=t := by
  have htd := hmax t hth (det_hankel_support_ne_zero v w hv hw)
  have hdt : d≤t := by
    by_contra hn
    have hz := det_hankel_eq_zero_of_support_lt v w (show t<d by omega)
    exact hd hz
  omega

def modifiedMoment {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) (k : ℕ) : ℤ :=
  moment v w (k+2)-2*a*moment v w (k+1)+a^2*moment v w k

theorem modifiedMoment_eq {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) (k : ℕ) :
    modifiedMoment v w a k=moment v (fun s => w s*(v s-a)^2) k := by
  unfold modifiedMoment moment
  rw [Finset.mul_sum,Finset.mul_sum]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [pow_add,pow_one,pow_two]
  ring

def modifiedHankel {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) (d : ℕ) :
    Matrix (Fin d) (Fin d) ℤ := fun i j => modifiedMoment v w a (i.val+j.val)

theorem modifiedHankel_eq {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) (d : ℕ) :
    modifiedHankel v w a d=hankel v (fun s => w s*(v s-a)^2) d := by
  ext i j
  exact modifiedMoment_eq v w a (i.val+j.val)

theorem modified_det_factor {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) :
    (modifiedHankel v w a t).det=(hankel v w t).det * ∏ s, (v s-a)^2 := by
  rw [modifiedHankel_eq,det_hankel_formula,det_hankel_formula,Finset.prod_mul_distrib]
  ring

theorem modified_det_zero_iff {t : ℕ} (v w : Fin t → ℤ) (a : ℤ)
    (hv : Function.Injective v) (hw : ∀ s, w s≠0) :
    (modifiedHankel v w a t).det=0 ↔ ∃ s, v s=a := by
  have hn := det_hankel_support_ne_zero v w hv hw
  rw [modified_det_factor,mul_eq_zero]
  simp only [hn,false_or,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
    sq_eq_zero_iff,sub_eq_zero]

end ThreeSum.FiniteMomentZeroDetector
end
section
/-! unit: Submission.ThreeSum.LightFiniteTable (from Submission/Submission/ThreeSum/LightFiniteTable.lean) -/

/-!
# Initialization of an arbitrary fixed finite table

The table is part of the finite program text.  The procedure writes every
entry using literal store instructions; no input-dependent advice is read.
-/

namespace ThreeSum.LightFiniteTable

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def stores : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | offset, x :: xs => (Stmt.seq ( .store ((Expr.op Op.add (v 0 ) ( k offset))) (k x) ) ( stores (offset+1) xs
))

theorem stores_ends (xs : List ℕ) (base offset : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+offset+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Ends lim P d (stores offset xs) ⟨frame [base],μ⟩ (5*xs.length)
      (fun σ => σ.loc=frame [base] ∧
        Seg σ.mem (base+offset) (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ σ.mem (base+offset) xs.length) := by
  induction xs generalizing offset μ with
  | nil =>
    exact Ends.skip ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x xs ih =>
    have haddr : base+offset < lim.space := by simp only [List.length_cons] at hspace; omega
    have haddrWord : ((base+offset : ℕ) : ℤ) ≤ lim.word := by
      exact (show ((base+offset : ℕ) : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (Nat.le_of_lt haddr)).trans hw
    have hoffWord : (offset : ℤ) ≤ lim.word := by
      have hle : (offset : ℤ) ≤ ((base+offset : ℕ) : ℤ) := by omega
      exact hle.trans haddrWord
    have hxWord := hvalues x (by simp)
    rw [stores]
    refine Ends.seq 5 (5*xs.length) ?_ (by simp; omega)
    refine Ends.storeTo (base+offset) (x : ℤ) ?_
      (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddrWord, hoffWord, hxWord, haddr] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    · have hh := ih (offset+1) (Function.update μ (base+offset) (x : ℤ))
        (by simp only [List.length_cons] at hspace; omega)
        (fun y hy => hvalues y (by simp [hy]))
      apply hh.mono le_rfl
      rintro σ ⟨hloc,hseg,hsame⟩
      refine ⟨hloc,?_,?_⟩
      · rw [List.map_cons,seg_cons]
        constructor
        · have ha := hsame (base+offset) (Or.inl (by omega))
          simpa using ha
        · simpa only [Nat.add_assoc] using hseg
      · intro a ha
        have houtside : a < base+(offset+1) ∨ base+(offset+1)+xs.length ≤ a := by
          simp only [List.length_cons] at ha
          omega
        rw [hsame a houtside]
        exact Function.update_of_ne (by simp only [List.length_cons] at ha; omega) _ _

def body (xs : List ℕ) : Stmt := (Stmt.seq ( stores 0 xs ) ( .set 0 (k xs.length)
))

theorem meets {p : ℕ} {xs : List ℕ} (hprog : P[p]? = some (body xs))
    (base : ℕ) (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Meets lim P p d [base] μ (5*xs.length+2)
      (fun r ν => r=(xs.length : ℤ) ∧
        Seg ν base (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ ν base xs.length) := by
  have hlenWord : (xs.length : ℤ) ≤ lim.word := by
    exact (show (xs.length : ℤ) ≤ (lim.space : ℤ) by exact_mod_cast (show xs.length ≤ lim.space by omega)).trans hw
  apply Meets.of_body hprog
  unfold body
  refine Ends.seq (5*xs.length) 2 ?_ le_rfl
  have hh := stores_ends (P := P) (d := d) xs base 0 μ hw (by simpa using hspace) hvalues
  apply hh.mono le_rfl
  rintro σ ⟨hloc,hseg,hsame⟩
  cases σ with
  | mk loc mem =>
    dsimp only at hloc hseg hsame ⊢
    subst loc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (xs.length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,by simpa using hseg,by simpa using hsame⟩

def program (xs : List ℕ) : Program := [body xs]

theorem program_meets (xs : List ℕ) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : base+xs.length ≤ lim.space)
    (hvalues : ∀ x ∈ xs, (x : ℤ) ≤ lim.word) :
    Meets lim (program xs) 0 d [base] μ (5*xs.length+2)
      (fun r ν => r=(xs.length : ℤ) ∧
        Seg ν base (xs.map (fun (x : ℕ) => (x : ℤ))) ∧
        SameOutside μ ν base xs.length) :=
  meets rfl base μ hw hspace hvalues

end ThreeSum.LightFiniteTable
end
section
/-! unit: Submission.ThreeSum.LightArgumentTable (from Submission/Submission/ThreeSum/LightArgumentTable.lean) -/

/-! Fixed-length runtime metadata headers are written by actual store instructions. -/
namespace ThreeSum.LightArgumentTable
open Light

def stores (offset : ℕ) : ℕ → Stmt
  | 0 => .skip
  | n+1 => (Stmt.seq ( .store ((Expr.op Op.add (v 0 ) ( k offset))) (v (offset+1)) ) ( stores (offset+1) n
))

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem stores_ends (xs : List ℤ) (base offset : ℕ) (loc μ : ℕ → ℤ)
    (hbase : loc 0=(base : ℤ))
    (hread : ∀ (i : ℕ) (hi : i<xs.length), loc (offset+i+1)=xs.getD i 0)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+offset+xs.length≤lim.space) :
    Ends lim P depth (stores offset xs.length) ⟨loc,μ⟩ (5*xs.length)
      (fun σ => σ.loc=loc ∧ Seg σ.mem (base+offset) xs ∧
        SameOutside μ σ.mem (base+offset) xs.length) := by
  induction xs generalizing offset μ with
  | nil => exact Ends.skip ⟨rfl,Seg.nil,SameOutside.refl⟩
  | cons x xs ih =>
    have haddr : base+offset<lim.space := by simp only [List.length_cons] at hspace; omega
    have haddrWord : ((base+offset : ℕ) : ℤ)≤lim.word :=
      (Int.ofNat_le.mpr (Nat.le_of_lt haddr)).trans hw
    have hoff : (offset : ℤ)≤lim.word := by omega
    have hx : loc (offset+1)=x := by simpa only [Nat.add_zero,List.getD_cons_zero] using hread 0 (by simp)
    simp only [List.length_cons,stores]
    refine Ends.seq 5 (5*xs.length) ?_ (by omega)
    refine Ends.storeLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbase, hx, haddr, haddrWord, hoff] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    have hrest := ih (offset+1) (Function.update μ (base+offset) x)
      (fun i hi => by simpa only [List.getD_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hread (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi))
      (by simp only [List.length_cons] at hspace; omega)
    simp only [Expr.val,Op.eval,hbase,hx,←Nat.cast_add,Int.toNat_natCast]
    apply hrest.mono le_rfl
    rintro σ ⟨hloc,hseg,hkeep⟩
    refine ⟨hloc,?_,?_⟩
    · rw [seg_cons]
      refine ⟨?_,?_⟩
      · have hh := hkeep (base+offset) (Or.inl (by omega))
        simpa using hh
      · simpa only [Nat.add_assoc] using hseg
    · intro a ha
      rw [hkeep a (by omega)]
      exact Function.update_of_ne (by omega) _ _

theorem meets {proc N : ℕ} (hp : P[proc]?=some (stores 0 N))
    (xs : List ℤ) (hlen : xs.length=N) (base : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : base+N≤lim.space) :
    Meets lim P proc depth ((base : ℤ)::xs) μ (5*N)
      (fun z ν => z=(base : ℤ) ∧ Seg ν base xs ∧ SameOutside μ ν base N) := by
  apply Meets.of_body hp
  have hh := stores_ends (P := P) (depth := depth) xs base 0 (frame ((base : ℤ)::xs)) μ rfl
    (fun i hi => by simp [frame]) hw (by simpa [hlen] using hspace)
  rw [hlen] at hh
  apply hh.mono le_rfl
  rintro σ ⟨hloc,hseg,hkeep⟩
  refine ⟨?_,by simpa using hseg,by simpa using hkeep⟩
  rw [hloc]
  rfl

end ThreeSum.LightArgumentTable
end


