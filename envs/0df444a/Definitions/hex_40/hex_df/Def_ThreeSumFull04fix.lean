-- Prove2me | Definitions.hex_40.hex_df.Def_ThreeSumFull04fix
-- name    : ThreeSumFull04fix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:55:04.334183+00:00
-- url     : https://prove2.me/theorems/40df8663-fc68-5055-811b-220aa303785a
-- title:
--   ThreeSumFull04fix
-- statement:
--   ThreeSumFull04fix following staged handoff handoffs/threesum/fullclosure/chunk_04fix.lean (cont-3). L1 import Def_ThreeSumFull03fix; build_04fix2 RESULT exit=0 wall=60 covering current sha, sandbox identical.
-- source:
--   Local v4.33.1 port; gate run129

import Definitions.hex_61.hex_4a.Def_ThreeSumFull03fix
import Mathlib
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Ring.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Aesop
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.RadixKeyLists (from Submission/Submission/ThreeSum/RadixKeyLists.lean) -/

/-!
# Exact product-list semantics for global radix-key construction

The key list retains every local occurrence, even when several records have
the same integer key. Each stage prepends one local record and computes its
positional hash. This is the order used by the concrete row constructor.
-/

namespace ThreeSum.RadixKeyLists

variable {α β : Type*}

theorem flatMap_length_uniform (xs : List α) (f : α → List β) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length=q) : (xs.flatMap f).length=xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,
      h x (by simp),ih (by intro a ha; exact h a (by simp [ha]))]
    ring

def step (p : ℤ) (base prev : List ℤ) : List ℤ :=
  base.flatMap fun x => prev.map fun y => x+p*y

theorem step_length (p : ℤ) (base prev : List ℤ) :
    (step p base prev).length=base.length*prev.length :=
  flatMap_length_uniform base _ prev.length (by simp)

theorem step_take_succ (p : ℤ) (base prev : List ℤ) {i : ℕ} (hi : i < base.length) :
    step p (base.take (i+1)) prev = step p (base.take i) prev ++
      prev.map (fun y => base[i]+p*y) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [step,List.flatMap_append,List.flatMap_singleton]

def values (p : ℤ) (base : List ℤ) : ℕ → List ℤ
  | 0 => [0]
  | j+1 => step p base (values p base j)

theorem values_length (p : ℤ) (base : List ℤ) (j : ℕ) :
    (values p base j).length=base.length^j := by
  induction j with
  | zero => simp [values]
  | succ j ih => rw [values,step_length,ih,pow_succ']

/-- Original records, before taking integer keys. Distinct records remain
distinct even if their keys coincide. -/
def tuples (base : List α) : ℕ → List (List α)
  | 0 => [[]]
  | j+1 => base.flatMap fun a => (tuples base j).map (List.cons a)

theorem tuples_length (base : List α) (j : ℕ) :
    (tuples base j).length=base.length^j := by
  induction j with
  | zero => simp [tuples]
  | succ j ih =>
    rw [tuples,flatMap_length_uniform base _ (base.length^j) (by simp [ih]),pow_succ']

theorem mem_tuples (base : List α) (j : ℕ) (xs : List α) :
    xs ∈ tuples base j ↔ xs.length=j ∧ ∀ a ∈ xs, a ∈ base := by
  induction j generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ j ih =>
    cases xs with
    | nil => simp [tuples]
    | cons a xs =>
      simp only [tuples,List.mem_flatMap,List.mem_map,List.cons.injEq,
        ih,List.length_cons,Nat.add_right_cancel_iff,List.mem_cons,forall_eq_or_imp]
      constructor
      · rintro ⟨b,hb,ys,⟨hlen,hsub⟩,rfl,rfl⟩
        exact ⟨hlen,hb,hsub⟩
      · rintro ⟨hlen,hb,hsub⟩
        exact ⟨a,hb,xs,⟨hlen,hsub⟩,rfl,rfl⟩

theorem tuples_nodup (base : List α) (hbase : base.Nodup) (j : ℕ) :
    (tuples base j).Nodup := by
  induction j with
  | zero => simp [tuples]
  | succ j ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a ha
      exact ih.map (fun xs ys he => (List.cons.inj he).2)
    · exact hbase.imp (fun {a b} hab xs hxs hys => by
        obtain ⟨tail,_,rfl⟩ := List.mem_map.mp hxs
        obtain ⟨other,_,he⟩ := List.mem_map.mp hys
        exact hab (List.cons.inj he).1.symm)

theorem values_eq_map (p : ℤ) (raw : α → ℤ) (base : List α) (j : ℕ) :
    values p (base.map raw) j = (tuples base j).map (Radix.positionalHash p raw) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [values,step,tuples,List.flatMap_map,List.map_flatMap,List.map_map,ih]
    apply List.flatMap_congr
    intro a ha
    simp only [Function.comp_def,Radix.positionalHash]

theorem values_bounded (p U : ℕ) (base : List ℤ)
    (hbase : ∀ x ∈ base, |x| ≤ (U : ℤ)) (j : ℕ) :
    ∀ z ∈ values (p : ℤ) base j, |z| ≤ ((U*(p+1)^j : ℕ) : ℤ) := by
  induction j with
  | zero =>
    intro z hz
    have hz0 : z=0 := by simpa only [values,List.mem_singleton] using hz
    subst z
    simp
  | succ j ih =>
    intro z hz
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hkey := hbase a ha
    have htail := ih y hy
    have hpow : 1 ≤ (p+1)^j := one_le_pow₀ (by omega)
    have hU : (U : ℤ) ≤ ((U*(p+1)^j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right U (by omega : 0 < (p+1)^j))
    calc
      |a+(p : ℤ)*y| ≤ |a|+(p : ℤ)*|y| := by
        simpa only [abs_mul,Int.abs_natCast] using abs_add_le a ((p : ℤ)*y)
      _ ≤ (U : ℤ)+(p : ℤ)*((U*(p+1)^j : ℕ) : ℤ) :=
        add_le_add hkey (mul_le_mul_of_nonneg_left htail (Int.natCast_nonneg _))
      _ ≤ ((U*(p+1)^j : ℕ) : ℤ)+(p : ℤ)*((U*(p+1)^j : ℕ) : ℤ) :=
        add_le_add hU le_rfl
      _ = ((U*(p+1)^(j+1) : ℕ) : ℤ) := by push_cast; rw [pow_succ]; ring

end ThreeSum.RadixKeyLists
end

section
/-! unit: Submission.ThreeSum.MaskErase (from Submission/Submission/ThreeSum/MaskErase.lean) -/

/-!
# Deleting one coordinate from an integer subset mask

The routine inspects the highest remaining power of two at each recursive
step. It uses no division or scan proportional to the mask's numeric value.
-/

namespace ThreeSum.MaskErase

open Finset
open scoped BigOperators
open SubsetAddress

def eraseMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L+1, a, m =>
    if m < 2^L then eraseMask L a m
    else if a = L then m-2^L
    else 2^L + eraseMask L a (m-2^L)

theorem eraseMask_le {L a m : ℕ} (hm : m < 2^L) : eraseMask L a m ≤ m := by
  induction L generalizing m with
  | zero => simp [eraseMask]
  | succ L ih =>
    by_cases hlo : m < 2^L
    · simpa only [eraseMask, hlo, ite_true] using ih hlo
    · have hm' : m-2^L < 2^L := by rw [pow_succ] at hm; omega
      rw [eraseMask, if_neg hlo]
      split
      · exact Nat.sub_le _ _
      · have hh := ih hm'
        omega

private theorem subset_range_pred {L : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (L+1)) (hL : L ∉ s) : s ⊆ Finset.range L := by
  intro i hi
  have h := Finset.mem_range.mp (hs hi)
  have hn : i ≠ L := by rintro rfl; exact hL hi
  exact Finset.mem_range.mpr (by omega)

theorem eraseMask_maskOf {L : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range L) (a : ℕ) :
    eraseMask L a (maskOf s) = maskOf (s.erase a) := by
  induction L generalizing s with
  | zero =>
    have he : s = ∅ := by simpa using hs
    subst s
    simp [eraseMask, maskOf]
  | succ L ih =>
    by_cases hL : L ∈ s
    · have ht : s.erase L ⊆ Finset.range L :=
        subset_range_pred ((Finset.erase_subset L s).trans hs) (Finset.notMem_erase _ _)
      have he : 2^L + maskOf (s.erase L) = maskOf s :=
        Finset.add_sum_erase s (fun i => 2^i) hL
      have hb := (maskOf_isMask ht).1
      have hlo : ¬maskOf s < 2^L := by omega
      rw [eraseMask, if_neg hlo]
      have hsub : maskOf s - 2^L = maskOf (s.erase L) := by omega
      rw [hsub]
      by_cases ha : a = L
      · simp only [ha, ite_true]
      · rw [if_neg ha, ih (s.erase L) ht]
        have hL' : L ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm ha, hL⟩
        have heer : (s.erase L).erase a = (s.erase a).erase L := by
          ext i
          simp only [Finset.mem_erase]
          tauto
        rw [heer]
        exact Finset.add_sum_erase (s.erase a) (fun i => 2^i) hL'
    · have hs' := subset_range_pred hs hL
      have hlo := (maskOf_isMask hs').1
      rw [eraseMask, if_pos hlo]
      exact ih s hs'

theorem natPositions_erase {L : ℕ} (s : Finset (Fin L)) (a : Fin L) :
    natPositions (s.erase a) = (natPositions s).erase a.val := by
  exact Finset.map_erase Fin.valEmbedding s a

theorem eraseMask_subsetMask {L : ℕ} (s : Finset (Fin L)) (a : Fin L) :
    eraseMask L a.val (subsetMask s) = subsetMask (s.erase a) := by
  rw [subsetMask, eraseMask_maskOf _ (natPositions_subset s),
    ← natPositions_erase, ← subsetMask]

theorem eraseMask_ne_iff {L : ℕ} (s : Finset (Fin L)) (a : Fin L) :
    eraseMask L a.val (subsetMask s) ≠ subsetMask s ↔ a ∈ s := by
  rw [eraseMask_subsetMask, (subsetMask_injective L).ne_iff, Finset.erase_ne_self]

theorem eraseMask_lt_iff {L : ℕ} (s : Finset (Fin L)) (a : Fin L) :
    eraseMask L a.val (subsetMask s) < subsetMask s ↔ a ∈ s := by
  have hb := eraseMask_le (a := a.val) (subsetMask_isMask s).1
  rw [lt_iff_le_and_ne]
  simpa only [hb, true_and] using eraseMask_ne_iff s a

theorem eraseMask_isMask {L : ℕ} (s : Finset (Fin L)) (a : Fin L) (ha : a ∈ s) :
    IsMask L (s.card-1) (eraseMask L a.val (subsetMask s)) := by
  rw [eraseMask_subsetMask, ← Finset.card_erase_of_mem ha]
  exact subsetMask_isMask (s.erase a)

end ThreeSum.MaskErase
end

section
/-! unit: Submission.ThreeSum.LightMaskErase (from Submission/Submission/ThreeSum/LightMaskErase.lean) -/

/-!
# Machine deletion of one mask coordinate

Each call decreases the remaining width. Powers of two are table reads;
there is no division, advice, or loop proportional to the mask value.
-/

namespace ThreeSum.LightMaskErase

open Light ThreeSum.MaskErase ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments are remaining width, coordinate, mask, original width, power
base. Local 5 retains the next bit index across the recursive call. -/
def body (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 0)))
    ((Stmt.seq (.set 5 ((Expr.op Op.sub (v 0 ) ( k 1))) ) (
      .ite ((Cond.lt (v 2 ) ( M ((Expr.op Op.add (v 4 ) ( v 5))))))
        (.call pSelf [v 5,v 1,v 2,v 3,v 4] 0)
        (.ite ((Cond.eq (v 1 ) ( v 5)))
          (.set 0 ((Expr.op Op.sub (v 2 ) ( M ((Expr.op Op.add (v 4 ) ( v 5)))))))
          ((Stmt.seq (.call pSelf [v 5,v 1,(Expr.op Op.sub (v 2 ) ( M ((Expr.op Op.add (v 4 ) ( v 5))))),v 3,v 4] 0 ) (
            .set 0 ((Expr.op Op.add (M ((Expr.op Op.add (v 4 ) ( v 5))) ) ( v 0))))))))))
    (.set 0 (k 0))

def time (L : ℕ) : ℕ := 100*L+30

theorem meets {pErase W powers : ℕ} (hprog : P[pErase]? = some (body pErase))
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) :
    ∀ L a m : ℕ, L ≤ W → a ≤ W → m < 2^L →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pErase d [L,a,m,W,powers] μ (time L)
        (fun r μ' => r = (eraseMask L a m : ℤ) ∧ μ' = μ) := by
  have hpowW : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have h : (2^W : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast h : ((2^W : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  intro L
  induction L with
  | zero =>
    intro a m hL ha hm d hd
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩
  | succ L ih =>
    intro a m hL ha hm d hd
    have hLW : L ≤ W := by omega
    have hpm := hpowers L hLW
    have hpow : (2^L : ℕ) ≤ 2^W := Nat.pow_le_pow_right (by decide) hLW
    have hpowZ : ((2^L : ℕ) : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast hpow : ((2^L : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ)).trans hpowW
    have hpowN : (0 : ℤ) ≤ μ (powers+L) := by rw [hpm]; exact Int.natCast_nonneg _
    have hmW : m < 2^W := hm.trans_le (Nat.pow_le_pow_right (by decide) hL)
    have hmZ : (m : ℤ) < ((2^W : ℕ) : ℤ) := by exact_mod_cast hmW
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hpm hpowZ hmZ hpowW
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((m : ℤ) < μ (powers+L)) (fun hloZ => ?_) (fun hhiZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hlo : m < 2^L := by rw [hpm] at hloZ; exact_mod_cast hloZ
      have hchild := ih a m hLW ha hlo (d+1) (by omega)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      exact ⟨by simpa [eraseMask,hlo] using hr,rfl⟩
    · have hhi : ¬m < 2^L := by
        intro hh
        apply hhiZ
        rw [hpm]
        exact_mod_cast hh
      have hpLe : 2^L ≤ m := Nat.le_of_not_gt hhi
      have hpLeZ : ((2^L : ℕ) : ℤ) ≤ m := by exact_mod_cast hpLe
      have hrest : m-2^L < 2^L := by rw [pow_succ] at hm; omega
      have hsub : (m : ℤ)-((2^L : ℕ) : ℤ) = ((m-2^L : ℕ) : ℤ) := by omega
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hpLeZ hsub
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((a : ℤ) = (L : ℤ)) (fun haZ => ?_) (fun hnaZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have haL : a = L := by exact_mod_cast haZ
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (m-2^L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm, hsub, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpm, hsub, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpm, hsub, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [eraseMask,hhi,haL],rfl⟩
      · have haL : a ≠ L := by exact_mod_cast hnaZ
        have hchild := ih a (m-2^L) hLW ha hrest (d+1) (by omega)
        have hb := eraseMask_le (a := a) hrest
        have hs : 2^L + eraseMask L a (m-2^L) ≤ m := by omega
        have hsZ : ((2^L : ℕ) : ℤ)+(eraseMask L a (m-2^L) : ℤ) ≤ m := by
          exact_mod_cast hs
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hsZ
        have heNonneg : (0 : ℤ) ≤ eraseMask L a (m-2^L) := Int.natCast_nonneg _
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm, hsub, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpm, hsub, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpm, hsub, time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
        subst μ₁
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^L + eraseMask L a (m-2^L) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm, hr, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpm, hr, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpm, hr, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp [eraseMask,hhi,haL],rfl⟩

def program : Program := [body 0]

theorem program_meets {μ : ℕ → ℤ} {L a m W powers d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hpowers : Powers μ powers W)
    (hL : L ≤ W) (ha : a ≤ W) (hm : m < 2^L) (hd : d+L ≤ lim.depth) :
    Meets lim program 0 d [L,a,m,W,powers] μ (time L)
      (fun r μ' => r = (eraseMask L a m : ℤ) ∧ μ' = μ) :=
  meets rfl μ hw hspace hword hpowers L a m hL ha hm d hd

end ThreeSum.LightMaskErase
end

section
/-! unit: Submission.ThreeSum.MaskDecode (from Submission/Submission/ThreeSum/MaskDecode.lean) -/

/-!
# The inverse interpretation of enumerated subset masks

Decoding is used only to state the meaning of machine table cells. The
enumeration itself is the guarded cardinality-layer routine.
-/

namespace ThreeSum.MaskDecode

open Finset
open scoped BigOperators
open SubsetAddress

def decode (L m : ℕ) : Finset (Fin L) := univ.filter fun i => i.val ∈ m.bitIndices

private theorem bitIndices_subset {L m : ℕ} (hm : m < 2^L) :
    m.bitIndices.toFinset ⊆ Finset.range L := by
  intro i hi
  have hp := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
  apply Finset.mem_range.mpr
  by_contra hn
  have hh : 2^L ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn)
  omega

theorem natPositions_decode {L m : ℕ} (hm : m < 2^L) :
    natPositions (decode L m) = m.bitIndices.toFinset := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hi
    rw [← he]
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
  · intro hi
    have hiL := Finset.mem_range.mp (bitIndices_subset hm hi)
    apply Finset.mem_map.mpr
    refine ⟨⟨i, hiL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact List.mem_toFinset.mp hi

theorem subsetMask_decode {L m : ℕ} (hm : m < 2^L) : subsetMask (decode L m) = m := by
  rw [subsetMask, natPositions_decode hm, maskOf]
  exact Finset.sum_toFinset_bitIndices_two_pow m

theorem decode_subsetMask {L : ℕ} (s : Finset (Fin L)) : decode L (subsetMask s) = s := by
  apply subsetMask_injective L
  exact subsetMask_decode (subsetMask_isMask s).1

theorem decode_card {L m : ℕ} (hm : m < 2^L) : (decode L m).card = weight L m := by
  have h := (subsetMask_isMask (decode L m)).2
  rw [subsetMask_decode hm] at h
  exact h.symm

theorem decode_card_layer {L k m : ℕ} (hm : m ∈ enumerateLayer L k) :
    (decode L m).card = k := by
  have h := (mem_enumerateLayer L k m).mp hm
  rw [decode_card h.1, h.2]

theorem decoded_layer_complete {L k : ℕ} (s : Finset (Fin L)) (hs : s.card = k) :
    s ∈ (enumerateLayer L k).map (decode L) := by
  apply List.mem_map.mpr
  refine ⟨subsetMask s, (mem_enumerateLayer L k _).mpr ?_, decode_subsetMask s⟩
  simpa only [hs] using subsetMask_isMask s

theorem decoded_downset_complete {L cut : ℕ} (s : Finset (Fin L)) (hs : s.card ≤ cut) :
    s ∈ (enumerateDownset L cut).map (decode L) := by
  exact List.mem_map.mpr ⟨subsetMask s, subsetMask_mem_enumeration hs, decode_subsetMask s⟩

end ThreeSum.MaskDecode
end

section
/-! unit: Submission.ThreeSum.LightMaskBits (from Submission/Submission/ThreeSum/LightMaskBits.lean) -/

/-! # A literal Boolean coordinate row for a subset mask -/

namespace ThreeSum.LightMaskBits

open Light LightSubsetAddress MaskErase

def bit (L m j : ℕ) : ℕ := if eraseMask L j m = m then 0 else 1

theorem bit_le (L m j : ℕ) : bit L m j ≤ 1 := by unfold bit; split <;> omega

theorem bit_subsetMask {L : ℕ} (s : Finset (Fin L)) (j : Fin L) :
    bit L (SubsetAddress.subsetMask s) j.val = if j ∈ s then 1 else 0 := by
  have h := eraseMask_ne_iff s j
  unfold bit
  split <;> split <;> simp_all

theorem bit_decode {L m : ℕ} (hm : m < 2^L) (j : Fin L) :
    bit L m j.val = if j ∈ MaskDecode.decode L m then 1 else 0 := by
  simpa only [MaskDecode.subsetMask_decode hm] using bit_subsetMask (MaskDecode.decode L m) j

def loopBody (pErase : ℕ) : Stmt :=
  .for 4 (v 0) (
    (Stmt.seq (
    .call pErase [v 0,v 4,v 1,v 0,v 3] 5 ) (
    .ite ((Cond.eq (v 5 ) ( v 1))) (.store ((Expr.op Op.add (v 2 ) ( v 4))) (k 0)) (.store ((Expr.op Op.add (v 2 ) ( v 4))) (k 1)))))

def body (pPowers pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 3,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 5 ) (
  loopBody pErase
))

def time (L : ℕ) : ℕ := powTableTime (L+1)+L*(LightMaskErase.time L+80)+50

def Inv (μ : ℕ → ℤ) (L m dst work i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [L,m,dst,work,i,r],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (bit L m j : ℤ)) ∧ Powers μ' work L ∧
    KeptBut μ μ' work dst L

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hpowers : P[pPowers]? = some powTableBody)
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L m dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+1 ≤ lim.depth)
    (hspace : work+(L+1) ≤ lim.space) (hdst : dst+L ≤ work)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word) (hm : m < 2^L) :
    Meets lim P pMain d [L,m,dst,work] μ (time L)
      (fun _ μ' => (∀ j < L, μ' (dst+j) = (bit L m j : ℤ)) ∧
        Powers μ' work L ∧ KeptBut μ μ' work dst L) := by
  have hpL : ((2^L : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))).trans hword
  have hmZ : (m : ℤ) < lim.word := (Int.ofNat_lt.mpr hm).trans_le hpL
  have htwo : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work) (L := L+1) (b := 2)
    hpowers hw hspace (by
      intro j hj
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro r μ₁ ⟨hpow,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpow' : Powers μ₁ work L := powers_of_segment hpow
  unfold loopBody
  refine Ends.for (Inv μ L m dst work) L (LightMaskErase.time L+72) ?_ ?_ ?_ ?_
  · refine ⟨r,μ₁,?_,?_,hpow',?_⟩
    · simp [update_frame_setLocal]
    · intro j hj; omega
    · intro a ⟨ha,hout⟩; exact hkept a (Or.inl ha)
  · rintro j _ hj _ ⟨r,μ',rfl,written,pows,kept⟩
    have hc := LightMaskErase.meets (W := L) (powers := work) herase μ' hw hspace hword pows
      L j m le_rfl (by omega) hm (d+1) (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro v μ₂ ⟨hv,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((v : ℤ) = (m : ℤ)) (fun heZ => ?_) (fun hnZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have he : eraseMask L j m = m := by exact_mod_cast hv.symm.trans heZ
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,v,Function.update μ' (dst+j) 0,by simp [update_frame_setLocal],?_,?_,?_⟩
      · intro a ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
        · rw [Function.update_of_ne (by omega)]
          exact written a ha
        · simp [bit,he]
      · intro a ha
        rw [Function.update_of_ne (by omega)]
        exact pows a ha
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact kept a ⟨ha,hout⟩
    · have he : eraseMask L j m ≠ m := by
        intro hh
        apply hnZ
        simpa [hh] using hv
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,v,Function.update μ' (dst+j) 1,by simp [update_frame_setLocal],?_,?_,?_⟩
      · intro a ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
        · rw [Function.update_of_ne (by omega)]
          exact written a ha
        · simp [bit,he]
      · intro a ha
        rw [Function.update_of_ne (by omega)]
        exact pows a ha
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact kept a ⟨ha,hout⟩
  · rintro _ _ ⟨r,μ',rfl,written,pows,kept⟩
    exact ⟨written,pows,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_,_⟩
    simp

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets
    {μ : ℕ → ℤ} {L m dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+1 ≤ lim.depth)
    (hspace : work+(L+1) ≤ lim.space) (hdst : dst+L ≤ work)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word) (hm : m < 2^L) :
    Meets lim program 0 d [L,m,dst,work] μ (time L)
      (fun _ μ' => (∀ j < L, μ' (dst+j) = (bit L m j : ℤ)) ∧
        Powers μ' work L ∧ KeptBut μ μ' work dst L) :=
  meets rfl rfl rfl hw hd hspace hdst hword hm

theorem time_bound (L : ℕ) : time L ≤ 300*(L+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightMaskBits
end

section
/-! unit: Submission.ThreeSum.LightBooleanDot (from Submission/Submission/ThreeSum/LightBooleanDot.lean) -/

/-!
# A checked Boolean inner product

The local-cover search uses this literal memory scan to count targets
covered by a candidate and still active. No set-cardinality oracle is an
instruction of the program.
-/

namespace ThreeSum.LightBooleanDot

open Light Finset
open scoped BigOperators

def dot (f g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * g i

theorem dot_zero (f g : ℕ → ℕ) : dot f g 0 = 0 := by simp [dot]

theorem dot_succ (f g : ℕ → ℕ) (j : ℕ) :
    dot f g (j+1) = dot f g j + f j*g j := sum_range_succ _ _

theorem dot_le (f g : ℕ → ℕ) {n j : ℕ}
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1) (hj : j ≤ n) :
    dot f g j ≤ j := by
  unfold dot
  calc
    _ ≤ ∑ _i ∈ range j, 1 := by
      apply sum_le_sum
      intro i hi
      have hin : i < n := (mem_range.mp hi).trans_le hj
      exact (Nat.mul_le_mul (hf i hin) (hg i hin)).trans (by decide)
    _ = j := by simp

def loopBody : Stmt :=
  .set 3 ((Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (M ((Expr.op Op.add (v 0 ) ( v 4))) ) ( M ((Expr.op Op.add (v 1 ) ( v 4))))))))

def body : Stmt :=
  (Stmt.seq (
  .set 3 (k 0) ) (Stmt.seq (
  .for 4 (v 2) loopBody ) (
  .set 0 (v 3)
)))

def time (n : ℕ) : ℕ := 32*n+20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {srcA srcB n : ℕ} (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : srcA+n ≤ lim.space) (hB : srcB+n ≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i) = (f i : ℤ))
    (hreadB : ∀ i < n, μ (srcB+i) = (g i : ℤ))
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [srcA,srcB,n] μ (time n)
      (fun r μ' => r = (dot f g n : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 32*n+6)
    (Q := fun σ => σ = ⟨frame [(srcA : ℤ),srcB,n,dot f g n,n],μ⟩)
    (fun j σ => σ = ⟨frame [(srcA : ℤ),srcB,n,dot f g j,j],μ⟩)
    n 24 ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [dot_zero,update_frame_setLocal]
  · rintro j _ hj _ rfl
    have ha := hreadA j hj
    have hb := hreadB j hj
    have hf' := hf j hj
    have hg' := hg j hj
    have hm : f j*g j ≤ 1 := (Nat.mul_le_mul hf' hg').trans (by decide)
    have hmZ : (f j : ℤ)*g j ≤ 1 := by exact_mod_cast hm
    have hn : (0 : ℤ) ≤ (f j : ℤ)*g j := by positivity
    have hs := dot_le f g hf hg (j := j+1) (by omega)
    have hsZ : (dot f g (j+1) : ℤ) ≤ lim.word := by
      have hsn : dot f g (j+1) ≤ lim.space := by omega
      exact (by exact_mod_cast hsn : (dot f g (j+1) : ℤ) ≤ lim.space).trans hw
    have hsCast : (dot f g j : ℤ)+(f j : ℤ)*g j = dot f g (j+1) := by
      simp [dot_succ]
    unfold loopBody
    refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ha, hb, hsCast] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [ha,hb,hsCast,update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hshape
    rw [hshape]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dot f g n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {srcA srcB n : ℕ} (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : srcA+n ≤ lim.space) (hB : srcB+n ≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i) = (f i : ℤ))
    (hreadB : ∀ i < n, μ (srcB+i) = (g i : ℤ))
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [srcA,srcB,n] μ (time n)
      (fun r μ' => r = (dot f g n : ℤ) ∧ μ' = μ) :=
  meets rfl f g hw hA hB hreadA hreadB hf hg hword

end ThreeSum.LightBooleanDot
end

section
/-! unit: Submission.ThreeSum.LocalMaskGraph (from Submission/Submission/ThreeSum/LocalMaskGraph.lean) -/

/-!
# Concrete integer indices for the local disjoint-subset graph

The finite list is the already checked layer-mask enumeration. Its Boolean
coordinate rows make disjointness an ordinary zero Boolean inner product.
-/

namespace ThreeSum.LocalMaskGraph

open Finset SubsetAddress MaskDecode
open scoped BigOperators

def maskAt (L h i : ℕ) : ℕ := (enumerateLayer L h).getD i 0
def setAt (L h i : ℕ) : Finset (Fin L) := decode L (maskAt L h i)
def vertexCount (L h : ℕ) : ℕ := L.choose h

theorem maskAt_mem {L h i : ℕ} (hi : i < vertexCount L h) :
    maskAt L h i ∈ enumerateLayer L h := by
  have hi' : i < (enumerateLayer L h).length := by simpa [vertexCount,enumerateLayer_length] using hi
  unfold maskAt
  rw [List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

theorem maskAt_spec {L h i : ℕ} (hi : i < vertexCount L h) :
    IsMask L h (maskAt L h i) := (mem_enumerateLayer L h _).mp (maskAt_mem hi)

theorem setAt_card {L h i : ℕ} (hi : i < vertexCount L h) : (setAt L h i).card = h :=
  decode_card_layer (maskAt_mem hi)

theorem subsetMask_setAt {L h i : ℕ} (hi : i < vertexCount L h) :
    subsetMask (setAt L h i) = maskAt L h i := subsetMask_decode (maskAt_spec hi).1

theorem maskAt_injective {L h i j : ℕ} (hi : i < vertexCount L h) (hj : j < vertexCount L h)
    (he : maskAt L h i = maskAt L h j) : i=j := by
  have hi' : i < (enumerateLayer L h).length := by simpa [vertexCount,enumerateLayer_length] using hi
  have hj' : j < (enumerateLayer L h).length := by simpa [vertexCount,enumerateLayer_length] using hj
  exact (List.getD_inj hi' hj' (enumerateLayer_nodup L h)).mp he

theorem setAt_injective {L h i j : ℕ} (hi : i < vertexCount L h) (hj : j < vertexCount L h)
    (he : setAt L h i = setAt L h j) : i=j := by
  apply maskAt_injective hi hj
  rw [← subsetMask_setAt hi,← subsetMask_setAt hj,he]

theorem setAt_complete {L h : ℕ} (s : Finset (Fin L)) (hs : s.card=h) :
    ∃ i < vertexCount L h, setAt L h i=s := by
  have hm : subsetMask s ∈ enumerateLayer L h := (mem_enumerateLayer L h _).mpr (by
    simpa only [hs] using subsetMask_isMask s)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,by simpa [vertexCount,enumerateLayer_length] using hi,?_⟩
  unfold setAt maskAt
  rw [List.getD_eq_getElem _ _ hi,he,decode_subsetMask]

theorem dot_bits {L : ℕ} (s t : Finset (Fin L)) :
    LightBooleanDot.dot (LightMaskBits.bit L (subsetMask s))
      (LightMaskBits.bit L (subsetMask t)) L = (s ∩ t).card := by
  unfold LightBooleanDot.dot
  rw [← Fin.sum_univ_eq_sum_range]
  have he : (s ∩ t) = (univ : Finset (Fin L)).filter (fun i => i ∈ s ∧ i ∈ t) := by
    ext i
    simp
  rw [he,Finset.card_filter]
  apply sum_congr rfl
  intro i hi
  rw [LightMaskBits.bit_subsetMask s i,LightMaskBits.bit_subsetMask t i]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht]

theorem dot_zero_iff {L : ℕ} (s t : Finset (Fin L)) :
    LightBooleanDot.dot (LightMaskBits.bit L (subsetMask s))
      (LightMaskBits.bit L (subsetMask t)) L = 0 ↔ Disjoint s t := by
  rw [dot_bits,Finset.card_eq_zero]
  exact Finset.disjoint_iff_inter_eq_empty.symm

theorem indexed_dot_zero_iff {L h i j : ℕ}
    (hi : i < vertexCount L h) (hj : j < vertexCount L h) :
    LightBooleanDot.dot (LightMaskBits.bit L (maskAt L h i))
      (LightMaskBits.bit L (maskAt L h j)) L = 0 ↔ Disjoint (setAt L h i) (setAt L h j) := by
  rw [← subsetMask_setAt hi,← subsetMask_setAt hj]
  exact dot_zero_iff _ _

theorem indexed_edge_iff {L h i j : ℕ}
    (hi : i < vertexCount L h) (hj : j < vertexCount L h) :
    LightBooleanDot.dot (LightMaskBits.bit L (maskAt L h i))
      (LightMaskBits.bit L (maskAt L h j)) L = 0 ↔
      (setAt L h i,setAt L h j) ∈ LayerCounts.edgeSet L h := by
  rw [LayerCounts.mem_edgeSet,indexed_dot_zero_iff hi hj]
  simp only [setAt_card hi,setAt_card hj,true_and]

end ThreeSum.LocalMaskGraph
end

section
/-! unit: Submission.ThreeSum.GlobalKeyEnumeration (from Submission/Submission/ThreeSum/GlobalKeyEnumeration.lean) -/

/-!
# Literal global-output records behind the radix key array

Local records use the verified layer enumerator's order and retain every
schedule occurrence. Cartesian extension enumerates each original global
output once. Mapping to integers may introduce equal values; the key array
retains all of those separate incidences.
-/

namespace ThreeSum.GlobalKeyEnumeration

open GlobalEncoding LocalGraph LocalCoverBounds LocalHashMoments
open RadixKeyLists
open scoped BigOperators

set_option maxHeartbeats 1800000

def layerRecord (h : ℕ) (i : Fin ((512*h).choose (2*h))) :
    {Q // Q ∈ LayerCounts.vertices (512*h) (2*h)} :=
  ⟨LocalMaskGraph.setAt (512*h) (2*h) i,
    LayerCounts.mem_vertices.mpr (LocalMaskGraph.setAt_card i.isLt)⟩

theorem layerRecord_injective (h : ℕ) : Function.Injective (layerRecord h) := by
  intro i j he
  apply Fin.ext
  exact LocalMaskGraph.setAt_injective i.isLt j.isLt (congrArg Subtype.val he)

theorem layerRecord_surjective (h : ℕ) : Function.Surjective (layerRecord h) := by
  intro Q
  obtain ⟨i,hi,he⟩ := LocalMaskGraph.setAt_complete Q.val
    (LayerCounts.mem_vertices.mp Q.property)
  exact ⟨⟨i,hi⟩,Subtype.ext he⟩

def layers (h : ℕ) := List.ofFn (layerRecord h)

theorem layers_length (h : ℕ) : (layers h).length=outputCount (512*h) h := by
  simp [layers,outputCount]

theorem mem_layers (h : ℕ) (Q : {Q // Q ∈ LayerCounts.vertices (512*h) (2*h)}) :
    Q ∈ layers h := by
  obtain ⟨i,rfl⟩ := layerRecord_surjective h Q
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem layers_nodup (h : ℕ) : (layers h).Nodup :=
  List.nodup_ofFn_ofInjective (layerRecord_injective h)

def localRecords (h : ℕ) : List (OutputBlock h) :=
  (List.finRange (scheduleSize h)).product (layers h)

theorem localRecords_length (h : ℕ) :
    (localRecords h).length=scheduleSize h*outputCount (512*h) h := by
  calc
    _ = (List.finRange (scheduleSize h)).length*(layers h).length :=
      List.length_product _ _
    _ = _ := by rw [List.length_finRange,layers_length]

theorem mem_localRecords (h : ℕ) (b : OutputBlock h) : b ∈ localRecords h := by
  exact List.mem_product.mpr ⟨List.mem_finRange _,mem_layers h b.2⟩

theorem localRecords_nodup (h : ℕ) : (localRecords h).Nodup :=
  (List.nodup_finRange _).product (layers_nodup h)

def localKeys (h : ℕ) : List ℤ := (localRecords h).map blockKey

def tupleOfList {α : Type*} {J : ℕ} (xs : List α) (hlen : xs.length=J) : Fin J → α :=
  fun i => xs.get (Fin.cast hlen.symm i)

theorem ofFn_tupleOfList {α : Type*} {J : ℕ} (xs : List α) (hlen : xs.length=J) :
    List.ofFn (tupleOfList xs hlen)=xs := by
  subst J
  exact List.ofFn_get xs

def globalRecords (h J : ℕ) : List (GlobalOutput h J) :=
  (tuples (localRecords h) J).attach.map fun xs =>
    tupleOfList xs.val ((mem_tuples _ _ _).mp xs.property).1

theorem globalRecords_length (h J : ℕ) :
    (globalRecords h J).length=scheduleSize h^J*outputCount (512*h) h^J := by
  simp [globalRecords,tuples_length,localRecords_length,mul_pow]

theorem mem_globalRecords (h J : ℕ) (q : GlobalOutput h J) :
    q ∈ globalRecords h J := by
  have hx : List.ofFn q ∈ tuples (localRecords h) J :=
    (mem_tuples _ _ _).mpr ⟨List.length_ofFn,fun b _ => mem_localRecords h b⟩
  apply List.mem_map.mpr
  refine ⟨⟨List.ofFn q,hx⟩,by simp,?_⟩
  funext i
  simp [tupleOfList]

theorem globalRecords_nodup (h J : ℕ) : (globalRecords h J).Nodup := by
  apply ((tuples_nodup _ (localRecords_nodup h) J).attach).map
  intro xs ys he
  apply Subtype.ext
  have he' := congrArg List.ofFn he
  simpa only [ofFn_tupleOfList] using he'

def globalKeys (h J : ℕ) : List ℤ :=
  values (localPrime h : ℤ) (localKeys h) J

/-- Exact array identity, not merely equality of the set of key values. -/
theorem globalKeys_eq_map (h J : ℕ) :
    globalKeys h J=(globalRecords h J).map globalKey := by
  rw [globalKeys,localKeys,values_eq_map]
  unfold globalRecords
  rw [List.map_map]
  symm
  calc
    _ = (tuples (localRecords h) J).attach.map
        (fun xs => Radix.positionalHash (localPrime h) blockKey xs.val) := by
      apply List.map_congr_left
      intro xs _
      simp only [Function.comp_def,globalKey,ofFn_tupleOfList]
    _ = _ := by simp

theorem globalKeys_length (h J : ℕ) :
    (globalKeys h J).length=scheduleSize h^J*outputCount (512*h) h^J := by
  rw [globalKeys_eq_map,List.length_map,globalRecords_length]

theorem rawOutput_abs_le {h L : ℕ} (w : Weight L (LocalField h))
    (Q : Finset (Fin L)) : |rawOutput w Q| ≤ ((L*localPrime h : ℕ) : ℤ) := by
  unfold rawOutput
  calc
    _ ≤ ∑ i : Fin L, |if i ∈ Q then (0 : ℤ) else
        ((w (i,true)).val : ℤ)-((w (i,false)).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L, (localPrime h : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ Q
      · simp [hi]
      · simp only [hi,ite_false]
        have ht : ((w (i,true)).val : ℤ) < (localPrime h : ℤ) := by
          exact_mod_cast (w (i,true)).val_lt
        have hf : ((w (i,false)).val : ℤ) < (localPrime h : ℤ) := by
          exact_mod_cast (w (i,false)).val_lt
        exact abs_le.mpr ⟨by omega,by omega⟩
    _ = _ := by simp

theorem localKeys_bounded (h : ℕ) :
    ∀ x ∈ localKeys h, |x| ≤ ((512*h*localPrime h : ℕ) : ℤ) := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact rawOutput_abs_le _ _

theorem globalKeys_bounded (h J : ℕ) :
    ∀ x ∈ globalKeys h J,
      |x| ≤ (((512*h*localPrime h)*(localPrime h+1)^J : ℕ) : ℤ) :=
  values_bounded _ _ _ (localKeys_bounded h) J

end ThreeSum.GlobalKeyEnumeration
end

section
/-! unit: Submission.ThreeSum.OutputDecodeOrder (from Submission/Submission/ThreeSum/OutputDecodeOrder.lean) -/

/-!
# Exact physical tuple indices for output decoding

The product enumerator is lexicographic: its first block is the outermost
choice. Repeated integer key values have no role in these index equations.
The recursive decoder takes the final coordinate by division and remainder.
-/

namespace ThreeSum.OutputDecodeOrder

open RadixKeyLists

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {α β : Type*}

theorem getD_flatMap_uniform (xs : List α) (f : α → List β) (q : ℕ)
    (hf : ∀ x ∈ xs, (f x).length=q) (da : α) (db : β)
    {z r : ℕ} (hz : z < xs.length) (hr : r < q) :
    (xs.flatMap f).getD (z*q+r) db = (f (xs.getD z da)).getD r db := by
  induction xs generalizing z with
  | nil => simp at hz
  | cons x xs ih =>
    have hlen : (f x).length=q := hf x (by simp)
    have htail : ∀ a ∈ xs, (f a).length=q := fun a ha => hf a (by simp [ha])
    cases z with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getD_cons_zero,List.flatMap_cons]
      exact List.getD_append _ _ _ _ (by omega)
    | succ z =>
      have hz' : z < xs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hz
      have hoff : (z+1)*q+r-q=z*q+r := by simp only [Nat.add_mul,one_mul]; omega
      rw [List.flatMap_cons,List.getD_append_right _ _ _ _ (by
        rw [hlen]
        simp only [Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        omega),hlen]
      rw [hoff,List.getD_cons_succ]
      exact ih htail hz'

theorem tuples_succ_right (base : List α) (J : ℕ) :
    tuples base (J+1) = (tuples base J).flatMap fun xs => base.map fun a => xs++[a] := by
  induction J with
  | zero =>
    have hh : base.flatMap (fun a => [[a]]) = base.map (fun a => [a]) := by
      induction base with
      | nil => rfl
      | cons a xs ih => simp [ih]
    simpa [tuples] using hh
  | succ J ih =>
    calc
      _ = base.flatMap (fun a => (tuples base (J+1)).map (List.cons a)) := rfl
      _ = base.flatMap (fun a => ((tuples base J).flatMap
          (fun xs => base.map (fun b => xs++[b]))).map (List.cons a)) := by rw [ih]
      _ = (base.flatMap (fun a => (tuples base J).map (List.cons a))).flatMap
          (fun xs => base.map (fun a => xs++[a])) := by
        simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,Function.comp_def,
          List.cons_append]
      _ = _ := rfl

def indices (m : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | J+1,k => indices m J (k/m)++[k%m]

theorem indices_length (m J k : ℕ) : (indices m J k).length=J := by
  induction J generalizing k with
  | zero => rfl
  | succ J ih => simp [indices,ih]

theorem indices_lt {m : ℕ} (hm : 0 < m) (J k : ℕ) :
    ∀ a ∈ indices m J k, a < m := by
  induction J generalizing k with
  | zero => simp [indices]
  | succ J ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih _ a ha
    · have he : a=k%m := by simpa using ha
      subst a
      exact Nat.mod_lt _ hm

theorem indices_getD_lt {m J k j : ℕ} (hm : 0 < m) (hj : j < J) :
    (indices m J k).getD j 0 < m := by
  rw [List.getD_eq_getElem _ _ (by rw [indices_length]; exact hj)]
  exact indices_lt hm J k _ (List.getElem_mem _)

theorem indices_getD_reverse (m J k : ℕ) {j : ℕ} (hj : j < J) :
    (indices m J k).getD (J-1-j) 0 = (k/m^j)%m := by
  induction J generalizing k j with
  | zero => omega
  | succ J ih =>
    cases j with
    | zero =>
      have hlen := indices_length m J (k/m)
      simp only [indices,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.sub_zero,pow_zero,Nat.div_one]
      rw [List.getD_append_right _ _ _ _ (by omega),hlen,Nat.sub_self]
      rfl
    | succ j =>
      have hj' : j < J := by omega
      have he : J+1-1-(j+1)=J-1-j := by omega
      simp only [indices,Nat.succ_eq_add_one]
      rw [he,List.getD_append _ _ _ _ (by rw [indices_length]; omega),ih (k/m) hj']
      rw [Nat.div_div_eq_div_mul,pow_succ']

theorem tuples_getD_indices (base : List α) (da : α) (hm : 0 < base.length)
    (J k : ℕ) (hk : k < base.length^J) :
    (tuples base J).getD k [] = (indices base.length J k).map (fun i => base.getD i da) := by
  induction J generalizing k with
  | zero =>
    have hk0 : k=0 := by simpa using hk
    subst k
    rfl
  | succ J ih =>
    have hq : k/base.length < base.length^J :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [pow_succ] using hk)
    have hr : k%base.length < base.length := Nat.mod_lt _ hm
    have hi : k/base.length < (tuples base J).length := by rwa [tuples_length]
    have hidx : k/base.length*base.length+k%base.length=k := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod k base.length
    conv_lhs => rw [tuples_succ_right,← hidx]
    rw [getD_flatMap_uniform _ _ base.length (by simp) [] [] hi hr]
    rw [List.getD_map_of_lt _ hr da []]
    rw [ih _ hq]
    simp only [indices,List.map_append,List.map_cons,List.map_nil]

end ThreeSum.OutputDecodeOrder
end

section
/-! unit: Submission.ThreeSum.BandCandidateRows (from Submission/Submission/ThreeSum/BandCandidateRows.lean) -/

/-!
# The exact physical band-owner record order

There is one four-cell record for every owner-table cell, in BC, AB, AC
rectangle order. A zero flag is a lookup miss. Successful records retain
their physical owner slot even when several owners produce the same triple.
-/

namespace ThreeSum.BandCandidateRows

open BandEnumeration

set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

inductive Mode where
  | bc | ab | ac
  deriving DecidableEq

structure Record where
  flag : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Inhabited

def make (mode : Mode) (i j r : ℕ) : Record :=
  match mode with
  | .bc => ⟨if 0 < r then 1 else 0,r-1,i,j⟩
  | .ab => ⟨if 0 < r then 1 else 0,i,j,r-1⟩
  | .ac => ⟨if 0 < r then 1 else 0,i,r-1,j⟩

def Record.cells(r : Record) : List ℤ := [r.flag,r.a,r.b,r.c]

def bc (A B C : Family) (j k : ℕ) : Record :=
  make .bc j k (LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j))

def ab (A B C : Family) (i j : ℕ) : Record :=
  make .ab i j (LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j))

def ac (A B C : Family) (i k : ℕ) : Record :=
  make .ac i k (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i))

def rect (m n : ℕ) (F : ℕ → ℕ → Record) : List Record :=
  (List.range m).flatMap fun i => (List.range n).map (F i)

def records (A B C : Family) : List Record :=
  rect B.size C.size (bc A B C) ++
    (rect A.size B.size (ab A B C) ++ rect A.size C.size (ac A B C))

def cells(rs : List Record) : List ℤ := rs.flatMap Record.cells

def slot (A B C : Family) : Owner A B C → ℕ
  | .inl (j,k) => j.val*C.size+k.val
  | .inr (i,.inl j) => B.size*C.size+i.val*B.size+j.val
  | .inr (i,.inr k) => B.size*C.size+A.size*B.size+i.val*C.size+k.val

def fromOwner (A B C : Family) : Owner A B C → Record
  | .inl (j,k) => bc A B C j.val k.val
  | .inr (i,.inl j) => ab A B C i.val j.val
  | .inr (i,.inr k) => ac A B C i.val k.val

def fromTriple {A B C : Family} (t : Triple A B C) : Record :=
  ⟨1,t.1.val,t.2.1.val,t.2.2.val⟩

theorem rect_length (m n : ℕ) (F : ℕ → ℕ → Record) : (rect m n F).length=m*n := by
  simp [rect,List.length_flatMap]

theorem records_length (A B C : Family) :
    (records A B C).length=LightBandEnumeration.count A.size B.size C.size := by
  simp only [records,List.length_append,rect_length,LightBandEnumeration.count]
  omega

theorem cells_length (rs : List Record) : (cells rs).length=4*rs.length := by
  induction rs with
  | nil => simp [cells]
  | cons r rs ih => simp only [cells,List.flatMap_cons,List.length_append,Record.cells,
      List.length_cons,List.length_nil] at *; omega

theorem index_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) : i*n+j < m*n := by
  have hh := Nat.mul_le_mul_right n (show i+1 ≤ m by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hh
  omega

theorem rect_getD {m n i j : ℕ} (F : ℕ → ℕ → Record) (hi : i < m) (hj : j < n) :
    (rect m n F).getD (i*n+j) default=F i j := by
  have hi' : i < (List.range m).length := by simpa using hi
  have hj' : j < (List.range n).length := by simpa using hj
  rw [rect,OutputDecodeOrder.getD_flatMap_uniform _ _ n (by simp) 0 default hi' hj]
  rw [List.getD_eq_getElem _ _ hi']
  simp only [List.getElem_range]
  rw [List.getD_map_of_lt _ hj' 0 default,List.getD_eq_getElem _ _ hj']
  simp only [List.getElem_range]

theorem slot_lt (A B C : Family) (o : Owner A B C) :
    slot A B C o < LightBandEnumeration.count A.size B.size C.size := by
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩
  · have hh := index_lt j.isLt k.isLt
    simp only [slot,LightBandEnumeration.count]
    omega
  · have hh := index_lt i.isLt j.isLt
    simp only [slot,LightBandEnumeration.count]
    omega
  · have hh := index_lt i.isLt k.isLt
    simp only [slot,LightBandEnumeration.count]
    omega

theorem records_getD_slot (A B C : Family) (o : Owner A B C) :
    (records A B C).getD (slot A B C o) default=fromOwner A B C o := by
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩
  · simp only [records,slot,fromOwner]
    rw [List.getD_append _ _ _ _ (by rw [rect_length]; exact index_lt j.isLt k.isLt)]
    exact rect_getD _ j.isLt k.isLt
  · simp only [records,slot,fromOwner]
    rw [List.getD_append_right _ _ _ _ (by rw [rect_length]; omega),rect_length]
    have hoff : B.size*C.size+i.val*B.size+j.val-B.size*C.size=i.val*B.size+j.val := by omega
    rw [hoff,List.getD_append _ _ _ _ (by rw [rect_length]; exact index_lt i.isLt j.isLt)]
    exact rect_getD _ i.isLt j.isLt
  · simp only [records,slot,fromOwner]
    rw [List.getD_append_right _ _ _ _ (by rw [rect_length]; omega),rect_length]
    have hoff : B.size*C.size+A.size*B.size+i.val*C.size+k.val-B.size*C.size=
        A.size*B.size+i.val*C.size+k.val := by omega
    rw [hoff,List.getD_append_right _ _ _ _ (by rw [rect_length]; omega),rect_length]
    have hoff' : A.size*B.size+i.val*C.size+k.val-A.size*B.size=i.val*C.size+k.val := by omega
    rw [hoff']
    exact rect_getD _ i.isLt k.isLt

theorem make_flag (mode : Mode) (i j r : ℕ) :
    (make mode i j r).flag=0 ∨ (make mode i j r).flag=1 := by
  cases mode <;> simp only [make] <;> split_ifs <;> simp

theorem make_flag_one_iff (mode : Mode) (i j r : ℕ) :
    (make mode i j r).flag=1 ↔ 0 < r := by
  cases mode <;> simp only [make] <;> split_ifs <;> simp_all

theorem fromOwner_sound (A B C : Family) (o : Owner A B C)
    (hf : (fromOwner A B C o).flag=1) :
    let r := fromOwner A B C o
    r.a < A.size ∧ r.b < B.size ∧ r.c < C.size ∧
      Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (r.a,r.b,r.c) := by
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩
  · have hp := (make_flag_one_iff .bc j.val k.val _).mp hf
    let r := LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j)
    have hr : r=(r-1)+1 := by omega
    have hs := LightBandEnumeration.lookup_sound A (i := r-1) hr
    have hB := B.nonempty j j.isLt
    have hC := C.nonempty k k.isLt
    refine ⟨hs.1,j.isLt,k.isLt,?_⟩
    change A.lower (r-1) ≤ C.upper k-B.lower j ∧ C.lower k-B.upper j ≤ A.upper (r-1)
    omega
  · have hp := (make_flag_one_iff .ab i.val j.val _).mp hf
    let r := LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j)
    have hr : r=(r-1)+1 := by omega
    have hs := LightBandEnumeration.lookup_sound C (i := r-1) hr
    have hA := A.nonempty i i.isLt
    have hB := B.nonempty j j.isLt
    refine ⟨i.isLt,j.isLt,hs.1,?_⟩
    change A.lower i ≤ C.upper (r-1)-B.lower j ∧ C.lower (r-1)-B.upper j ≤ A.upper i
    omega
  · have hp := (make_flag_one_iff .ac i.val k.val _).mp hf
    let r := LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i)
    have hr : r=(r-1)+1 := by omega
    have hs := LightBandEnumeration.lookup_sound B (i := r-1) hr
    have hA := A.nonempty i i.isLt
    have hC := C.nonempty k k.isLt
    refine ⟨i.isLt,hs.1,k.isLt,?_⟩
    change A.lower i ≤ C.upper k-B.lower (r-1) ∧ C.lower k-B.upper (r-1) ≤ A.upper i
    omega

theorem lookup_result (A : Family) (x : ℤ) (i : A.Index) (hi : A.lookup x=some i) :
    LightBandLookup.result A.lower A.upper A.size x=i.val+1 :=
  LightBandEnumeration.lookup_complete A i.isLt (A.lookup_sound x i hi).1 (A.lookup_sound x i hi).2

theorem fromOwner_of_candidate (A B C : Family) (o : Owner A B C) (t : Triple A B C)
    (hc : candidate A B C o=some t) : fromOwner A B C o=fromTriple t := by
  rcases o with ⟨j,k⟩ | ⟨i,j | k⟩
  · simp only [candidate] at hc
    cases he : A.lookup (C.lo k-B.hi j) with
    | none => simp [he] at hc
    | some a =>
      have ht : (a,j,k)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result A _ a he
      change LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j)=a.val+1 at hr
      simp [fromOwner,bc,make,hr,fromTriple]
  · simp only [candidate] at hc
    cases he : C.lookup (A.lo i+B.lo j) with
    | none => simp [he] at hc
    | some c =>
      have ht : (i,j,c)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result C _ c he
      change LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j)=c.val+1 at hr
      simp [fromOwner,ab,make,hr,fromTriple]
  · simp only [candidate] at hc
    cases he : B.lookup (C.lo k-A.lo i) with
    | none => simp [he] at hc
    | some b =>
      have ht : (i,b,k)=t := by simpa only [he,Option.map_some,Option.some.injEq] using hc
      subst t
      have hr := lookup_result B _ b he
      change LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i)=b.val+1 at hr
      simp [fromOwner,ac,make,hr,fromTriple]

theorem owner_covers (A B C : Family) (t : Triple A B C) (ht : relevant A B C t) :
    (records A B C).getD (slot A B C (owner A B C t)) default=fromTriple t := by
  rw [records_getD_slot]
  exact fromOwner_of_candidate A B C _ t (candidate_owner A B C t ht)

theorem count_bound {A B C : Family} {m : ℕ}
    (hA : A.size ≤ m) (hB : B.size ≤ m) (hC : C.size ≤ m) :
    (records A B C).length ≤ 3*m^2 := by
  rw [records_length]
  have hh := LightBandEnumeration.count_mono hA hB hC
  calc
    _ ≤ LightBandEnumeration.count m m m := hh
    _ = 3*m^2 := by unfold LightBandEnumeration.count; ring

end ThreeSum.BandCandidateRows
end

section
/-! unit: Submission.ThreeSum.LightScaleArray (from Submission/Submission/ThreeSum/LightScaleArray.lean) -/

/-! # A costed array scaling pass -/

namespace ThreeSum.LightScaleArray

open Light ThreeSum.LightArray

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt := pass 4 (v 2) (v 1) ((Expr.op Op.mul (v 3 ) ( M ((Expr.op Op.add (v 0 ) ( v 4))))))

def time (n : ℕ) : ℕ := 18*n+6

theorem meets {p src dst n : ℕ} {c : ℤ} {μ : ℕ → ℤ}
    (hp : P[p]? = some body)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : SourceSafe src dst n)
    (hword : ∀ i < n, |c*μ (src+i)| ≤ lim.word) :
    Meets lim P p d [src,dst,n,c] μ (time n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = c*μ (src+i)) ∧ SameOutside μ μ' dst n) := by
  refine .of_body hp (Ends.pass (fun i => c*μ (src+i))
    (fun i hi => ?_) ⟨fun i hi => wrote_done (f := fun i => c*μ (src+i)) hi,
      by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩ hw hdst rfl rfl (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hr := source_read (μ := μ) (f := fun i => c*μ (src+i)) hsep hi
  have hv := abs_le.mp (hword i hi)
  ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr] <;> omega)

def program : Program := [body]

theorem program_meets {src dst n : ℕ} {c : ℤ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : SourceSafe src dst n)
    (hword : ∀ i < n, |c*μ (src+i)| ≤ lim.word) :
    Meets lim program 0 d [src,dst,n,c] μ (time n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = c*μ (src+i)) ∧ SameOutside μ μ' dst n) :=
  meets rfl hw hsrc hdst hsep hword

end ThreeSum.LightScaleArray
end

section
/-! unit: Submission.ThreeSum.OneHotMask (from Submission/Submission/ThreeSum/OneHotMask.lean) -/

/-!
# Evaluating a one-hot hash from a subset mask

The executable recursion examines exactly one bit per level using a cached
power of two.  Its result is the sum of the selected symbol coefficients,
and is connected here to the raw hashes used by the global encoding.
-/

namespace ThreeSum.OneHotMask

open Finset SubsetAddress LocalHashMoments
open scoped BigOperators

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

def eval (w0 w1 : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L+1, m =>
    if m < 2^L then eval w0 w1 L m + w0 L
    else eval w0 w1 L (m-2^L) + w1 L

theorem eval_le {L m U : ℕ} {w0 w1 : ℕ → ℕ}
    (h0 : ∀ i < L, w0 i ≤ U) (h1 : ∀ i < L, w1 i ≤ U) :
    eval w0 w1 L m ≤ L*U := by
  induction L generalizing m with
  | zero => simp [eval]
  | succ L ih =>
    have h0L := h0 L (by omega)
    have h1L := h1 L (by omega)
    have h0' : ∀ i < L, w0 i ≤ U := fun i hi => h0 i (by omega)
    have h1' : ∀ i < L, w1 i ≤ U := fun i hi => h1 i (by omega)
    unfold eval
    split
    · have hh := ih (m := m) h0' h1'
      nlinarith
    · have hh := ih (m := m-2^L) h0' h1'
      nlinarith

private theorem subset_range_pred {L : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range (L+1)) (hL : L ∉ s) : s ⊆ range L := by
  intro i hi
  have h := mem_range.mp (hs hi)
  have hn : i ≠ L := by rintro rfl; exact hL hi
  exact mem_range.mpr (by omega)

theorem eval_maskOf {L : ℕ} (s : Finset ℕ) (hs : s ⊆ range L)
    (w0 w1 : ℕ → ℕ) :
    eval w0 w1 L (maskOf s) = ∑ i ∈ range L, if i ∈ s then w1 i else w0 i := by
  induction L generalizing s with
  | zero => simp [eval]
  | succ L ih =>
    by_cases hL : L ∈ s
    · have ht : s.erase L ⊆ range L :=
        subset_range_pred ((erase_subset L s).trans hs) (notMem_erase _ _)
      have he : 2^L + maskOf (s.erase L) = maskOf s :=
        add_sum_erase s (fun i => 2^i) hL
      have hlo : ¬maskOf s < 2^L := by omega
      have hsub : maskOf s-2^L = maskOf (s.erase L) := by omega
      rw [eval, if_neg hlo, hsub, ih (s.erase L) ht, sum_range_succ, if_pos hL]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hiL : i ≠ L := by have := mem_range.mp hi; omega
      by_cases hiS : i ∈ s <;> simp [hiS, hiL]
    · have ht := subset_range_pred hs hL
      have hlo := (maskOf_isMask ht).1
      rw [eval, if_pos hlo, ih s ht, sum_range_succ, if_neg hL]

def extend {L : ℕ} (f : Fin L → ℕ) (i : ℕ) : ℕ :=
  if hi : i < L then f ⟨i,hi⟩ else 0

@[simp] theorem extend_fin {L : ℕ} (f : Fin L → ℕ) (i : Fin L) :
    extend f i.val = f i := by simp [extend, i.isLt]

@[simp] theorem mem_natPositions {L : ℕ} (s : Finset (Fin L)) (i : Fin L) :
    i.val ∈ natPositions s ↔ i ∈ s := by
  simp only [natPositions, mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have hai : a = i := Fin.ext he
    simpa only [hai] using ha
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem eval_subsetMask {L : ℕ} (s : Finset (Fin L)) (w0 w1 : Fin L → ℕ) :
    eval (extend w0) (extend w1) L (subsetMask s) =
      ∑ i : Fin L, if i ∈ s then w1 i else w0 i := by
  rw [subsetMask, eval_maskOf _ (natPositions_subset s), Finset.sum_range]
  apply sum_congr rfl
  intro i _
  simp only [extend_fin, mem_natPositions]

theorem eval_rawLeft {h L : ℕ}
    (w : Weight L (LocalField h)) (s : Finset (Fin L)) :
    (eval (extend fun i => (w (i,false)).val) (extend fun i => (w (i,true)).val)
      L (subsetMask s) : ℤ) = GlobalEncoding.rawHash w (LocalGraph.leftWord s) := by
  rw [eval_subsetMask]
  unfold GlobalEncoding.rawHash
  push_cast
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [LocalGraph.leftWord, hi]

theorem eval_rawRight {h L : ℕ}
    (w : Weight L (LocalField h)) (s : Finset (Fin L)) :
    (eval (extend fun i => (w (i,true)).val) (extend fun i => (w (i,false)).val)
      L (subsetMask s) : ℤ) = GlobalEncoding.rawHash w (LocalGraph.rightWord s) := by
  rw [eval_subsetMask]
  unfold GlobalEncoding.rawHash
  push_cast
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [LocalGraph.rightWord, hi]

end ThreeSum.OneHotMask
end

section
/-! unit: Submission.ThreeSum.BlockRows (from Submission/Submission/ThreeSum/BlockRows.lean) -/

/-!
# Flattening a block family of subsets

The coordinates retain the block index explicitly. Joining and slicing are
mutually inverse, preserve Boolean set operations, and give exact cardinalities
for balanced full inputs and forced prefixes.
-/

namespace ThreeSum.BlockRows

open Finset
open scoped BigOperators

abbrev Coord (J L : ℕ) := Σ _i : Fin J, Fin L

def join {J L : ℕ} (I : Finset (Fin J)) (u : Fin J → Finset (Fin L)) :
    Finset (Coord J L) := I.sigma u

def flat {J L : ℕ} (u : Fin J → Finset (Fin L)) : Finset (Coord J L) := join univ u

def row {J L : ℕ} (S : Finset (Coord J L)) (i : Fin J) : Finset (Fin L) :=
  Finset.univ.filter fun x => Sigma.mk i x ∈ S

@[simp] theorem mem_join {J L : ℕ} {I : Finset (Fin J)}
    {u : Fin J → Finset (Fin L)} {i : Fin J} {x : Fin L} :
    Sigma.mk i x ∈ join I u ↔ i ∈ I ∧ x ∈ u i := Finset.mem_sigma

@[simp] theorem mem_flat {J L : ℕ} {u : Fin J → Finset (Fin L)}
    {i : Fin J} {x : Fin L} : Sigma.mk i x ∈ flat u ↔ x ∈ u i := by
  simp only [flat, mem_join, Finset.mem_univ, true_and]

@[simp] theorem mem_row {J L : ℕ} {S : Finset (Coord J L)} {i : Fin J} {x : Fin L} :
    x ∈ row S i ↔ Sigma.mk i x ∈ S := by
  simp only [row, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem row_flat {J L : ℕ} (u : Fin J → Finset (Fin L)) (i : Fin J) :
    row (flat u) i = u i := by ext x; simp

@[simp] theorem flat_row {J L : ℕ} (S : Finset (Coord J L)) : flat (row S) = S := by
  ext ⟨i, x⟩; simp

@[simp] theorem row_join {J L : ℕ} (I : Finset (Fin J))
    (u : Fin J → Finset (Fin L)) (i : Fin J) :
    row (join I u) i = if i ∈ I then u i else ∅ := by
  ext x
  by_cases hi : i ∈ I <;> simp [hi]

theorem row_subset {J L : ℕ} {S T : Finset (Coord J L)} (h : S ⊆ T) (i : Fin J) :
    row S i ⊆ row T i := by
  intro x hx
  exact mem_row.mpr (h (mem_row.mp hx))

theorem subset_iff_rows {J L : ℕ} {S T : Finset (Coord J L)} :
    S ⊆ T ↔ ∀ i, row S i ⊆ row T i := by
  constructor
  · exact row_subset
  · intro h ⟨i, x⟩ hx
    exact mem_row.mp (h i (mem_row.mpr hx))

@[simp] theorem row_union {J L : ℕ} (S T : Finset (Coord J L)) (i : Fin J) :
    row (S ∪ T) i = row S i ∪ row T i := by ext x; simp

@[simp] theorem row_sdiff {J L : ℕ} (S T : Finset (Coord J L)) (i : Fin J) :
    row (S \ T) i = row S i \ row T i := by ext x; simp

@[simp] theorem row_inter {J L : ℕ} (S T : Finset (Coord J L)) (i : Fin J) :
    row (S ∩ T) i = row S i ∩ row T i := by ext x; simp

theorem join_union_compl {J L : ℕ} (I : Finset (Fin J)) (u : Fin J → Finset (Fin L)) :
    join I u ∪ join Iᶜ u = flat u := by
  ext ⟨i, x⟩
  simp only [Finset.mem_union, mem_join, Finset.mem_compl, mem_flat]
  tauto

theorem join_disjoint_compl {J L : ℕ} (I : Finset (Fin J))
    (u v : Fin J → Finset (Fin L)) : Disjoint (join I u) (join Iᶜ v) := by
  apply Finset.disjoint_left.mpr
  intro ⟨i, x⟩ hx hy
  exact (Finset.mem_compl.mp (mem_join.mp hy).1) (mem_join.mp hx).1

theorem join_subset {J L : ℕ} (I : Finset (Fin J)) {u v : Fin J → Finset (Fin L)}
    (h : ∀ i ∈ I, u i ⊆ v i) : join I u ⊆ join I v := by
  intro ⟨i, x⟩ hx
  obtain ⟨hi, hx⟩ := mem_join.mp hx
  exact mem_join.mpr ⟨hi, h i hi hx⟩

theorem join_card {J L : ℕ} (I : Finset (Fin J)) (u : Fin J → Finset (Fin L)) :
    (join I u).card = ∑ i ∈ I, (u i).card := Finset.card_sigma _ _

theorem join_card_of_balance {J L h : ℕ} (I : Finset (Fin J))
    (u : Fin J → Finset (Fin L)) (hu : ∀ i ∈ I, (u i).card = h) :
    (join I u).card = I.card * h := by
  rw [join_card]
  simp only [Finset.sum_congr rfl hu, Finset.sum_const, Nat.nsmul_eq_mul]

theorem flat_card_of_balance {J L h : ℕ} (u : Fin J → Finset (Fin L))
    (hu : ∀ i, (u i).card = h) : (flat u).card = J * h := by
  simpa only [flat, Finset.card_univ, Fintype.card_fin] using
    join_card_of_balance (Finset.univ : Finset (Fin J)) u (fun i _ => hu i)

theorem card_of_balanced_rows {J L h : ℕ} (S : Finset (Coord J L))
    (hS : ∀ i, (row S i).card = h) : S.card = J * h := by
  rw [← flat_row S]
  exact flat_card_of_balance _ hS

def prefixIndices (J k : ℕ) : Finset (Fin J) := univ.filter fun i => i.val < k

@[simp] theorem mem_prefixIndices {J k : ℕ} {i : Fin J} :
    i ∈ prefixIndices J k ↔ i.val < k := by simp [prefixIndices]

/-- Size arithmetic for the actual remaining Q blocks. The parameter I is
any set of completed blocks, including the initial segment used in reporting. -/
theorem forced_sizes {J L h : ℕ} (I : Finset (Fin J))
    (Q u : Fin J → Finset (Fin L)) (hQ : ∀ i, (Q i).card = 2 * h)
    (hu : ∀ i ∈ I, u i ⊆ Q i ∧ (u i).card = h) :
    (join Iᶜ Q).card =
      (J * h - (join I u).card) +
      (J * h - (join I (fun i => Q i \ u i)).card) := by
  have hU := join_card_of_balance I u (fun i hi => (hu i hi).2)
  have hV := join_card_of_balance (h := h) I (fun i => Q i \ u i) (fun i hi => by
    rw [Finset.card_sdiff_of_subset (hu i hi).1, hQ i, (hu i hi).2]
    omega)
  have hR := join_card_of_balance Iᶜ Q (fun i _ => hQ i)
  have hcompl : Iᶜ.card = J - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hU, hV, hR, hcompl, ← Nat.sub_mul]
  ring

end ThreeSum.BlockRows
end

section
/-! unit: Submission.ThreeSum.RawIncidences (from Submission/Submission/ThreeSum/RawIncidences.lean) -/

/-!
# Original-index incidences in the guarded global encoding

An incidence retains its original input indices, its complete sequence of
chosen-map occurrences and retained local edges, and its signed arithmetic
lift. Equal input values remain distinct original indices. The lift is
unique for a fixed original triple and representation, so it does not add
a factor of three to the representation bound.
-/

namespace ThreeSum.RawIncidences

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding LocalCoverBounds

def lift (j : Fin 3) : ℤ := (j.val : ℤ) - 1

theorem lift_small (j : Fin 3) : Arithmetic.SmallLift (lift j) := by
  fin_cases j <;> simp [lift, Arithmetic.SmallLift]

theorem lift_injective : Function.Injective lift := by
  intro i j hij
  apply Fin.ext
  unfold lift at hij
  omega

theorem lift_complete {j : ℤ} (hj : Arithmetic.SmallLift j) : ∃ i : Fin 3, lift i = j := by
  rcases hj with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

abbrev ChoiceTuple (h J : ℕ) := Fin J → RetainedChoice h

instance retainedChoiceDecidableEq (h : ℕ) : DecidableEq (RetainedChoice h) := inferInstance

instance choiceTupleDecidableEq (h J : ℕ) : DecidableEq (ChoiceTuple h J) :=
  Fintype.decidablePiFintype

def tupleLeft {h J : ℕ} (t : ChoiceTuple h J) : ℤ :=
  Radix.positionalHash (localPrime h) rawLeft (List.ofFn t)

def tupleRight {h J : ℕ} (t : ChoiceTuple h J) : ℤ :=
  Radix.positionalHash (localPrime h) rawRight (List.ofFn t)

def tupleOutput {h J : ℕ} (t : ChoiceTuple h J) : GlobalOutput h J :=
  fun i => blockOfChoice (t i)

def tupleKey {h J : ℕ} (t : ChoiceTuple h J) : ℤ := globalKey (tupleOutput t)

theorem tupleKey_eq {h J : ℕ} (t : ChoiceTuple h J) :
    tupleKey t = tupleRight t - tupleLeft t := by
  rw [tupleKey, globalKey, tupleRight, tupleLeft, positionalHash_difference]
  congr 1
  exact List.map_ofFn.symm

def leftSignature {h J : ℕ} (t : ChoiceTuple h J) :=
  fun i : Fin J => (occurrence (t i), LocalGraph.left (edge (t i)))

def rightSignature {h J : ℕ} (t : ChoiceTuple h J) :=
  fun i : Fin J => (occurrence (t i), LocalGraph.right (edge (t i)))

private theorem positionalHash_map {α β : Type*} (p : ℤ) (f : α → β) (g : β → ℤ)
    (xs : List α) : Radix.positionalHash p g (xs.map f) =
      Radix.positionalHash p (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Radix.positionalHash, ih]

theorem tupleLeft_of_signature {h J : ℕ} {s t : ChoiceTuple h J}
    (he : leftSignature s = leftSignature t) : tupleLeft s = tupleLeft t := by
  have hraw : (fun i => rawLeft (s i)) = (fun i => rawLeft (t i)) := by
    funext i
    have hp := congrFun he i
    have ho := congrArg Prod.fst hp
    have hw := congrArg Prod.snd hp
    change occurrence (s i) = occurrence (t i) at ho
    change LocalGraph.left (edge (s i)) = LocalGraph.left (edge (t i)) at hw
    unfold rawLeft
    rw [ho, hw]
  have hl : (List.ofFn s).map rawLeft = (List.ofFn t).map rawLeft := by
    simpa only [List.map_ofFn, Function.comp_def] using congrArg List.ofFn hraw
  have hhash := congrArg (Radix.positionalHash (localPrime h) id) hl
  simpa only [positionalHash_map, id_eq, tupleLeft] using hhash

theorem tupleRight_of_signature {h J : ℕ} {s t : ChoiceTuple h J}
    (he : rightSignature s = rightSignature t) : tupleRight s = tupleRight t := by
  have hraw : (fun i => rawRight (s i)) = (fun i => rawRight (t i)) := by
    funext i
    have hp := congrFun he i
    have ho := congrArg Prod.fst hp
    have hw := congrArg Prod.snd hp
    change occurrence (s i) = occurrence (t i) at ho
    change LocalGraph.right (edge (s i)) = LocalGraph.right (edge (t i)) at hw
    unfold rawRight
    rw [ho, hw]
  have hl : (List.ofFn s).map rawRight = (List.ofFn t).map rawRight := by
    simpa only [List.map_ofFn, Function.comp_def] using congrArg List.ofFn hraw
  have hhash := congrArg (Radix.positionalHash (localPrime h) id) hl
  simpa only [positionalHash_map, id_eq, tupleRight] using hhash

def tupleOfList {h J : ℕ} (xs : List (RetainedChoice h)) (hlen : xs.length = J) :
    ChoiceTuple h J := fun i => xs.get (Fin.cast hlen.symm i)

theorem ofFn_tupleOfList {h J : ℕ} (xs : List (RetainedChoice h)) (hlen : xs.length = J) :
    List.ofFn (tupleOfList xs hlen) = xs := by
  subst J
  exact List.ofFn_get xs

theorem tuple_mem_representations {h J : ℕ} (t : ChoiceTuple h J) (b c : ℤ) :
    List.ofFn t ∈ representations h J b c ↔
      globalModulus h J ∣ b - tupleLeft t ∧ globalModulus h J ∣ c - tupleRight t := by
  rw [mem_representations]
  simp only [List.length_ofFn, true_and, tupleLeft, tupleRight]

theorem tuple_difference_congruence {h J : ℕ} {t : ChoiceTuple h J} {b c : ℤ}
    (ht : List.ofFn t ∈ representations h J b c) :
    globalModulus h J ∣ (c - b) - tupleKey t := by
  obtain ⟨hb, hc⟩ := (tuple_mem_representations t b c).mp ht
  rw [tupleKey_eq]
  rw [sub_sub_sub_comm]
  exact dvd_sub hc hb

abbrev Witness (h J : ℕ) := ChoiceTuple h J × Fin 3

instance witnessDecidableEq (h J : ℕ) : DecidableEq (Witness h J) := inferInstance

/-- Retained representations of a fixed original triple. The C target is
shifted by the common balancing offset, and the A key uses the same shift. -/
def witnesses (h J : ℕ) (P d a b c : ℤ) : Finset (Witness h J) :=
  Finset.univ.filter fun w : Witness h J =>
    List.ofFn w.1 ∈ representations h J (b % P) (c % P + d) ∧
      globalModulus h J ∣ (a % P + lift w.2 * P + d) - tupleKey w.1

theorem mem_witnesses {h J : ℕ} {P d a b c : ℤ} {w : Witness h J} :
    w ∈ witnesses h J P d a b c ↔
      List.ofFn w.1 ∈ representations h J (b % P) (c % P + d) ∧
        globalModulus h J ∣ (a % P + lift w.2 * P + d) - tupleKey w.1 := by
  simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and]

theorem witness_sound {h J : ℕ} {P d a b c : ℤ} {w : Witness h J}
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J)
    (hw : w ∈ witnesses h J P d a b c) : P ∣ c - b - a := by
  obtain ⟨hrep, hquery⟩ := mem_witnesses.mp hw
  have hdiff := tuple_difference_congruence hrep
  have hkey : Int.ModEq (globalModulus h J)
      (a % P + lift w.2 * P + d) (c % P + d - b % P) := by
    apply Int.modEq_of_dvd
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hdiff hquery
  exact Arithmetic.guarded_remainder_lift_sound hP hguard (lift_small w.2) hkey

theorem witnesses_nonempty {h J : ℕ} {P d a b c : ℤ}
    (hh : 0 < h) (hP : 0 < P) (hdiv : P ∣ c - b - a) :
    (witnesses h J P d a b c).Nonempty := by
  have heq : Int.ModEq P (c % P - b % P - a % P) (c - b - a) :=
    ((Int.mod_modEq c P).sub (Int.mod_modEq b P)).sub (Int.mod_modEq a P)
  have hnorm : P ∣ c % P - b % P - a % P := heq.dvd_iff.mpr hdiv
  obtain ⟨j, hj, he⟩ := Arithmetic.small_lift_exists hP
    (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)
    (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)
    (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP) hnorm
  obtain ⟨l, hl⟩ := lift_complete hj
  obtain ⟨xs, hxs⟩ := representations_nonempty hh J (b % P) (c % P + d)
  let hlen := ((mem_representations h J (b % P) (c % P + d) xs).mp hxs).1
  let t := tupleOfList xs hlen
  have ht : List.ofFn t ∈ representations h J (b % P) (c % P + d) := by
    simpa only [t, ofFn_tupleOfList] using hxs
  refine ⟨(t, l), mem_witnesses.mpr ⟨ht, ?_⟩⟩
  have hd := tuple_difference_congruence ht
  have htarget : a % P + lift l * P + d = (c % P + d) - b % P := by
    rw [hl]
    linarith
  simpa only [htarget] using hd

theorem witnesses_nonempty_iff {h J : ℕ} {P d a b c : ℤ}
    (hh : 0 < h) (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J) :
    (witnesses h J P d a b c).Nonempty ↔ P ∣ c - b - a := by
  constructor
  · rintro ⟨w, hw⟩
    exact witness_sound hP hguard hw
  · exact witnesses_nonempty hh hP

/-- Projection to the retained list is injective on the raw witnesses of
one original triple: the guard makes its lift unique. -/
theorem witness_projection_injective {h J : ℕ} {P d a b c : ℤ}
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J) :
    Set.InjOn (fun w : Witness h J => List.ofFn w.1) (witnesses h J P d a b c) := by
  intro w hw v hv he
  have ht : w.1 = v.1 := List.ofFn_injective he
  have hwq := (mem_witnesses.mp hw).2
  have hvq := (mem_witnesses.mp hv).2
  have hd : globalModulus h J ∣
      (a % P + lift w.2 * P + d) - (a % P + lift v.2 * P + d) := by
    rw [ht] at hwq
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hwq hvq
  have hj := Arithmetic.guarded_lift_unique hP hguard (lift_small w.2) (lift_small v.2) hd
  exact Prod.ext ht (lift_injective hj)

theorem witnesses_card_bound {h J : ℕ} {P d a b c : ℤ}
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J) :
    (witnesses h J P d a b c).card ≤ representationCap h J := by
  calc
    _ ≤ (representations h J (b % P) (c % P + d)).card := by
      apply Finset.card_le_card_of_injOn (fun w : Witness h J => List.ofFn w.1)
      · intro w hw
        exact (mem_witnesses.mp hw).1
      · exact witness_projection_injective hP hguard
    _ ≤ _ := representations_card_bound h J (b % P) (c % P + d)

theorem witnesses_card_eq_sum (h J : ℕ) (P d a b c : ℤ) :
    (witnesses h J P d a b c).card =
      ∑ t : ChoiceTuple h J, ∑ j : Fin 3,
        if globalModulus h J ∣ b % P - tupleLeft t ∧
          globalModulus h J ∣ c % P + d - tupleRight t ∧
          globalModulus h J ∣ (a % P + lift j * P + d) - tupleKey t
        then 1 else 0 := by
  rw [witnesses, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [tuple_mem_representations, and_assoc]

private theorem sum_four_swap {α β γ δ : Type*}
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (f : α → β → γ → δ → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d) =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

section OriginalIndices

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

abbrev Original (α β γ : Type*) := α × (β × γ)

def difference (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (t : Original α β γ) : ℤ :=
  c t.2.2 - b t.2.1 - a t.1

abbrev RawItem (h J : ℕ) (α β γ : Type*) := Σ _t : Original α β γ, Witness h J

/-- The band is a finite set of original index triples. It is part of the
owner data, rather than an additional representation choice. -/
def rawOn (h J : ℕ) (P d : ℤ) (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) : Finset (RawItem h J α β γ) :=
  T.sigma fun t => witnesses h J P d (a t.1) (b t.2.1) (c t.2.2)

theorem mem_rawOn {h J : ℕ} {P d : ℤ} {T : Finset (Original α β γ)}
    {a : α → ℤ} {b : β → ℤ} {c : γ → ℤ} {r : RawItem h J α β γ} :
    r ∈ rawOn h J P d T a b c ↔
      r.1 ∈ T ∧ r.2 ∈ witnesses h J P d (a r.1.1) (b r.1.2.1) (c r.1.2.2) :=
  Finset.mem_sigma

theorem raw_sound {h J : ℕ} {P d : ℤ} {T : Finset (Original α β γ)}
    {a : α → ℤ} {b : β → ℤ} {c : γ → ℤ} {r : RawItem h J α β γ}
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J)
    (hr : r ∈ rawOn h J P d T a b c) : P ∣ difference a b c r.1 :=
  witness_sound hP hguard (mem_rawOn.mp hr).2

theorem raw_complete {h J : ℕ} {P d : ℤ} {T : Finset (Original α β γ)}
    {a : α → ℤ} {b : β → ℤ} {c : γ → ℤ} {t : Original α β γ}
    (hh : 0 < h) (hP : 0 < P) (ht : t ∈ T) (hd : P ∣ difference a b c t) :
    ∃ r ∈ rawOn h J P d T a b c, r.1 = t := by
  obtain ⟨w, hw⟩ := witnesses_nonempty hh hP hd
  exact ⟨⟨t, w⟩, mem_rawOn.mpr ⟨ht, hw⟩, rfl⟩

theorem raw_true_triple_complete {h J : ℕ} {P d : ℤ} {T : Finset (Original α β γ)}
    {a : α → ℤ} {b : β → ℤ} {c : γ → ℤ} {t : Original α β γ}
    (hh : 0 < h) (hP : 0 < P) (ht : t ∈ T) (he : difference a b c t = 0) :
    ∃ r ∈ rawOn h J P d T a b c, r.1 = t :=
  raw_complete hh hP ht (by rw [he]; exact dvd_zero _)

theorem raw_owner_fiber_bound {h J : ℕ} {P d : ℤ} (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J) (t : Original α β γ) :
    ((rawOn h J P d T a b c).filter fun r => r.1 = t).card ≤ representationCap h J := by
  calc
    _ ≤ (witnesses h J P d (a t.1) (b t.2.1) (c t.2.2)).card := by
      apply Finset.card_le_card_of_injOn (fun r : RawItem h J α β γ => r.2)
      · intro r hr
        obtain ⟨hr, ht⟩ := Finset.mem_filter.mp hr
        have hw := (mem_rawOn.mp hr).2
        simpa only [Finset.mem_coe, ht] using hw
      · intro r hr s hs he
        have hrt := (Finset.mem_filter.mp hr).2
        have hst := (Finset.mem_filter.mp hs).2
        exact Sigma.ext (hrt.trans hst.symm) (heq_of_eq he)
    _ ≤ _ := witnesses_card_bound hP hguard

theorem raw_owner_weight_bound {h J : ℕ} {P d : ℤ} (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J) (t : Original α β γ) :
    Arithmetic.fiberWeight (rawOn h J P d T a b c) Sigma.fst (fun _ => 1) t ≤
      representationCap h J := by
  have he : Arithmetic.fiberWeight (rawOn h J P d T a b c) Sigma.fst (fun _ => 1) t =
      ((rawOn h J P d T a b c).filter fun r => r.1 = t).card := by
    simp only [Arithmetic.fiberWeight, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [he]
  exact raw_owner_fiber_bound T a b c hP hguard t

def rawMass (h J : ℕ) (P d : ℤ) (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) : ℕ := (rawOn h J P d T a b c).card

theorem rawMass_eq_sum_witnesses (h J : ℕ) (P d : ℤ) (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) :
    rawMass h J P d T a b c =
      ∑ t ∈ T, (witnesses h J P d (a t.1) (b t.2.1) (c t.2.2)).card :=
  Finset.card_sigma _ _

/-- Bucket multiplicity counts original B indices, including indices that
carry equal values. Only the left representation is inspected. -/
def leftBucket {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) (t : ChoiceTuple h J) : ℕ :=
  ∑ j ∈ B, if globalModulus h J ∣ b j % P - tupleLeft t then 1 else 0

/-- The right bucket uses the same common offset as the A query keys. -/
def rightBucket {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ) (t : ChoiceTuple h J) : ℕ :=
  ∑ j ∈ C, if globalModulus h J ∣ c j % P + d - tupleRight t then 1 else 0

theorem leftBucket_of_signature {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ)
    {s t : ChoiceTuple h J} (he : leftSignature s = leftSignature t) :
    leftBucket P B b s = leftBucket P B b t := by
  simp only [leftBucket, tupleLeft_of_signature he]

theorem rightBucket_of_signature {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ)
    {s t : ChoiceTuple h J} (he : rightSignature s = rightSignature t) :
    rightBucket P d C c s = rightBucket P d C c t := by
  simp only [rightBucket, tupleRight_of_signature he]

theorem bucket_product_eq_sum {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (t : ChoiceTuple h J) :
    leftBucket P B b t * rightBucket P d C c t =
      ∑ j ∈ B, ∑ k ∈ C,
        if globalModulus h J ∣ b j % P - tupleLeft t ∧
          globalModulus h J ∣ c k % P + d - tupleRight t then 1 else 0 := by
  unfold leftBucket rightBucket
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hL : globalModulus h J ∣ b j % P - tupleLeft t <;>
    by_cases hR : globalModulus h J ∣ c k % P + d - tupleRight t <;> simp [hL, hR]

theorem bucket_product_eq_card {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (t : ChoiceTuple h J) :
    leftBucket P B b t * rightBucket P d C c t =
      ((B ×ˢ C).filter fun p => globalModulus h J ∣ b p.1 % P - tupleLeft t ∧
        globalModulus h J ∣ c p.2 % P + d - tupleRight t).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  exact bucket_product_eq_sum P d B C b c t

/-- The mass computed by the product weights attached to retained disjoint
endpoint tuples and queried output keys. -/
def productMass (h J : ℕ) (P d : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) : ℕ :=
  ∑ i ∈ A, ∑ t : ChoiceTuple h J, ∑ j : Fin 3,
    if globalModulus h J ∣ (a i % P + lift j * P + d) - tupleKey t
    then leftBucket P B b t * rightBucket P d C c t else 0

/-- Exact expansion of all bucket products into original-index incidences.
No bucket-uniformity or multiplicity hypothesis is used. -/
theorem rawMass_eq_productMass (h J : ℕ) (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) :
    rawMass h J P d (A ×ˢ (B ×ˢ C)) a b c = productMass h J P d A B C a b c := by
  rw [rawMass_eq_sum_witnesses, Finset.sum_product]
  unfold productMass
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_product, witnesses_card_eq_sum]
  rw [sum_four_swap]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hq : globalModulus h J ∣ (a i % P + lift j * P + d) - tupleKey t
  · simp only [hq, and_true, ite_true]
    exact (bucket_product_eq_sum P d B C b c t).symm
  · simp only [hq, and_false, ite_false, Finset.sum_const_zero]

/-- The dense stopping rule uses the actual guarded incidences and the
actual radix multiplicity bound. Its score is the weighted false-count
quantity computed by the arithmetic histogram identities. -/
theorem dense_early_yes {h J : ℕ} {P d : ℤ} (T : Finset (Original α β γ))
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (aux : Finset ℤ)
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J)
    (hsep : ∀ t ∈ T, difference a b c t ≠ 0 → ∃ l ∈ aux, ¬l ∣ difference a b c t)
    (hlarge : representationCap h J * Arithmetic.weightedFalseCount T (difference a b c) aux P <
      rawMass h J P d T a b c) :
    ∃ t ∈ T, difference a b c t = 0 := by
  let good : Original α β γ → Prop :=
    fun t => t ∉ T ∨ ¬P ∣ difference a b c t ∨ difference a b c t = 0
  have hset : (Finset.univ.filter fun t : Original α β γ => ¬good t) =
      T.filter (fun t => P ∣ difference a b c t ∧ difference a b c t ≠ 0) := by
    ext t
    simp [good]
  have hcount : (Finset.univ.filter fun t : Original α β γ => ¬good t).card ≤
      Arithmetic.weightedFalseCount T (difference a b c) aux P := by
    rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Arithmetic.falseCount_le_weightedFalseCount T (difference a b c) aux P hsep
  have hmass : representationCap h J * Arithmetic.weightedFalseCount T (difference a b c) aux P <
      ∑ _r ∈ rawOn h J P d T a b c, (1 : ℕ) := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, rawMass] using hlarge
  obtain ⟨r, hr, _, hg⟩ := Arithmetic.early_yes
    (rawOn h J P d T a b c) Sigma.fst (fun _ => 1) good
    (representationCap h J) (Arithmetic.weightedFalseCount T (difference a b c) aux P)
    (fun t _ => raw_owner_weight_bound T a b c hP hguard t) hcount hmass
  have ht := (mem_rawOn.mp hr).1
  have hd := raw_sound hP hguard hr
  refine ⟨r.1, ht, ?_⟩
  rcases hg with hnot | hnot | hz
  · exact False.elim (hnot ht)
  · exact False.elim (hnot hd)
  · exact hz

theorem dense_early_yes_of_aux_product {h J : ℕ} {P d : ℤ}
    (T : Finset (Original α β γ)) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (aux : Finset ℤ) (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J)
    (hcop : (aux : Set ℤ).Pairwise (fun l r => IsCoprime l r))
    (hbound : ∀ t ∈ T, difference a b c t ≠ 0 →
      (difference a b c t).natAbs < (∏ l ∈ aux, l).natAbs)
    (hlarge : representationCap h J * Arithmetic.weightedFalseCount T (difference a b c) aux P <
      rawMass h J P d T a b c) :
    ∃ t ∈ T, difference a b c t = 0 := by
  apply dense_early_yes T a b c aux hP hguard _ hlarge
  intro t ht hn
  exact Arithmetic.exists_aux_not_dvd_of_prod_bound aux (difference a b c t)
    hcop hn (hbound t ht hn)

/-- The same stopping rule stated directly for the product-weight mass
computed for one band of A, B and C indices. -/
theorem productMass_early_yes {h J : ℕ} {P d : ℤ}
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (aux : Finset ℤ)
    (hP : 0 < P) (hguard : 4 * P ≤ globalModulus h J)
    (hsep : ∀ t ∈ A ×ˢ (B ×ˢ C), difference a b c t ≠ 0 →
      ∃ l ∈ aux, ¬l ∣ difference a b c t)
    (hlarge : representationCap h J *
      Arithmetic.weightedFalseCount (A ×ˢ (B ×ˢ C)) (difference a b c) aux P <
        productMass h J P d A B C a b c) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, a i + b j = c k := by
  have hm : representationCap h J *
      Arithmetic.weightedFalseCount (A ×ˢ (B ×ˢ C)) (difference a b c) aux P <
        rawMass h J P d (A ×ˢ (B ×ˢ C)) a b c := by
    simpa only [rawMass_eq_productMass] using hlarge
  obtain ⟨t, ht, he⟩ := dense_early_yes (A ×ˢ (B ×ˢ C)) a b c aux hP hguard hsep hm
  obtain ⟨ha, hb, hc⟩ := by simpa only [Finset.mem_product] using ht
  refine ⟨t.1, ha, t.2.1, hb, t.2.2, hc, ?_⟩
  unfold difference at he
  omega

end OriginalIndices

end ThreeSum.RawIncidences
end

section
/-! unit: Submission.ThreeSum.Subset (from Submission/Submission/ThreeSum/Subset.lean) -/

/-!
# Exact subset identities used by the proposed 3SUM algorithm

This module proves the algebraic identities, rather than taking the claimed
algorithm or its running time as an assumption.  `zeta` is the ordinary finite
subset sum; `mobius` is its signed inverse.  The fixed-cardinality specialization
is the identity used by the repeated histogram construction.
-/

namespace ThreeSum.Subset

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Ordinary zeta transform on the finite-subset lattice. -/
def zeta (f : Finset α → ℤ) (q : Finset α) : ℤ :=
  ∑ s ∈ q.powerset, f s

/-- Signed Möbius transform on the finite-subset lattice. -/
def mobius (f : Finset α → ℤ) (q : Finset α) : ℤ :=
  ∑ s ∈ q.powerset, (-1 : ℤ) ^ (q.card - s.card) * f s

theorem zeta_insert (f : Finset α → ℤ) {q : Finset α} {a : α}
    (ha : a ∉ q) :
    zeta f (insert a q) = zeta f q + zeta (fun s => f (insert a s)) q := by
  exact Finset.sum_powerset_insert ha f

theorem mobius_congr (q : Finset α) {f g : Finset α → ℤ}
    (h : ∀ s ⊆ q, f s = g s) : mobius f q = mobius g q := by
  apply Finset.sum_congr rfl
  intro s hs
  rw [h s (Finset.mem_powerset.mp hs)]

theorem mobius_add (f g : Finset α → ℤ) (q : Finset α) :
    mobius (fun s => f s + g s) q = mobius f q + mobius g q := by
  simp only [mobius, mul_add, Finset.sum_add_distrib]

theorem mobius_insert (f : Finset α → ℤ) {q : Finset α} {a : α}
    (ha : a ∉ q) :
    mobius f (insert a q) =
      mobius (fun s => f (insert a s)) q - mobius f q := by
  unfold mobius
  rw [Finset.sum_powerset_insert ha]
  have hleft :
      (∑ s ∈ q.powerset, (-1 : ℤ) ^ ((insert a q).card - s.card) * f s) =
      -(∑ s ∈ q.powerset, (-1 : ℤ) ^ (q.card - s.card) * f s) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hs)
    have hexp : (insert a q).card - s.card = (q.card - s.card) + 1 := by
      rw [Finset.card_insert_of_notMem ha]
      omega
    rw [hexp, pow_succ]
    ring
  have hright :
      (∑ s ∈ q.powerset,
        (-1 : ℤ) ^ ((insert a q).card - (insert a s).card) * f (insert a s)) =
      ∑ s ∈ q.powerset, (-1 : ℤ) ^ (q.card - s.card) * f (insert a s) := by
    apply Finset.sum_congr rfl
    intro s hs
    have has : a ∉ s := fun h => ha ((Finset.mem_powerset.mp hs) h)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
      Nat.add_sub_add_right]
  rw [hleft, hright]
  ring

/-- Exact Möbius inversion. The proof is induction on the finite output set. -/
theorem mobius_zeta (f : Finset α → ℤ) (q : Finset α) :
    mobius (zeta f) q = f q := by
  induction q using Finset.induction_on generalizing f with
  | empty => simp [mobius, zeta]
  | @insert a q ha ih =>
      rw [mobius_insert (zeta f) ha]
      have hchange :
          mobius (fun s => zeta f (insert a s)) q =
          mobius (fun s => zeta f s + zeta (fun t => f (insert a t)) s) q := by
        apply mobius_congr
        intro s hs
        exact zeta_insert f (fun h => ha (hs h))
      rw [hchange, mobius_add, ih f, ih (fun s => f (insert a s))]
      ring

/-- Union convolution, before the fixed-cardinality disjointness reduction. -/
def unionConvolution (f g : Finset α → ℤ) (q : Finset α) : ℤ :=
  ∑ s ∈ q.powerset, ∑ v ∈ q.powerset,
    if s ∪ v = q then f s * g v else 0

private theorem powerset_subset_of_subset {u q : Finset α} (h : u ⊆ q) :
    u.powerset ⊆ q.powerset := by
  intro s hs
  exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans h)

private theorem unionConvolution_extend (f g : Finset α → ℤ)
    {u q : Finset α} (hu : u ⊆ q) :
    unionConvolution f g u =
      ∑ s ∈ q.powerset, ∑ v ∈ q.powerset,
        if s ∪ v = u then f s * g v else 0 := by
  have hp := powerset_subset_of_subset hu
  unfold unionConvolution
  calc
    _ = ∑ s ∈ u.powerset, ∑ v ∈ q.powerset,
          if s ∪ v = u then f s * g v else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_subset hp
      intro v hv hvu
      have hne : s ∪ v ≠ u := by
        intro he
        apply hvu
        apply Finset.mem_powerset.mpr
        rw [← he]
        exact Finset.subset_union_right
      simp only [hne, ite_false]
    _ = _ := by
      apply Finset.sum_subset hp
      intro s hs hsu
      apply Finset.sum_eq_zero
      intro v hv
      have hne : s ∪ v ≠ u := by
        intro he
        apply hsu
        apply Finset.mem_powerset.mpr
        rw [← he]
        exact Finset.subset_union_left
      simp only [hne, ite_false]

theorem zeta_unionConvolution (f g : Finset α → ℤ) (q : Finset α) :
    zeta (unionConvolution f g) q = zeta f q * zeta g q := by
  unfold zeta
  calc
    _ = ∑ u ∈ q.powerset, ∑ s ∈ q.powerset, ∑ v ∈ q.powerset,
          if s ∪ v = u then f s * g v else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact unionConvolution_extend f g (Finset.mem_powerset.mp hu)
    _ = ∑ s ∈ q.powerset, ∑ v ∈ q.powerset, ∑ u ∈ q.powerset,
          if s ∪ v = u then f s * g v else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
    _ = ∑ s ∈ q.powerset, ∑ v ∈ q.powerset, f s * g v := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro v hv
      have huv : s ∪ v ∈ q.powerset :=
        Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hv))
      rw [Finset.sum_eq_single (s ∪ v)]
      · simp
      · intro u hu hne
        simp only [Ne.symm hne, ite_false]
      · intro h
        exact False.elim (h huv)
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- The signed product of two ordinary zeta transforms counts exact unions. -/
theorem mobius_zeta_product (f g : Finset α → ℤ) (q : Finset α) :
    mobius (fun t => zeta f t * zeta g t) q = unionConvolution f g q := by
  have heq : (fun t => zeta f t * zeta g t) = zeta (unionConvolution f g) := by
    funext t
    exact (zeta_unionConvolution f g t).symm
  rw [heq, mobius_zeta]

/-- If the input sizes add to the output size, an exact union is disjoint. -/
theorem disjoint_of_union_card {s v q : Finset α}
    (hu : s ∪ v = q) (hc : q.card = s.card + v.card) : Disjoint s v := by
  apply Finset.card_union_eq_card_add_card.mp
  simpa only [hu] using hc

/-- The single-sum disjoint subset convolution used by the algorithm. -/
def disjointConvolution (f g : Finset α → ℤ) (q : Finset α) : ℤ :=
  ∑ s ∈ q.powerset, f s * g (q \ s)

theorem unionConvolution_eq_disjointConvolution
    (f g : Finset α → ℤ) (q : Finset α) (a b : ℕ)
    (hf : ∀ s, f s ≠ 0 → s.card = a)
    (hg : ∀ v, g v ≠ 0 → v.card = b)
    (hq : q.card = a + b) :
    unionConvolution f g q = disjointConvolution f g q := by
  unfold unionConvolution disjointConvolution
  apply Finset.sum_congr rfl
  intro s hs
  have hsq := Finset.mem_powerset.mp hs
  by_cases hfs : f s = 0
  · simp [hfs]
  have hcompl : q \ s ∈ q.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  rw [Finset.sum_eq_single (q \ s)]
  · have hU : s ∪ (q \ s) = q := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hsq hx
        · exact hx
      · intro hx
        by_cases hxs : x ∈ s
        · exact Or.inl hxs
        · exact Or.inr ⟨hx, hxs⟩
    simp only [hU, ite_true]
  · intro v hv hne
    by_cases hu : s ∪ v = q
    · by_cases hgv : g v = 0
      · simp [hgv]
      have hd : Disjoint s v := disjoint_of_union_card hu (by rw [hf s hfs, hg v hgv]; exact hq)
      have he : v = q \ s := by
        ext x
        simp only [Finset.mem_sdiff]
        constructor
        · intro hx
          refine ⟨?_, ?_⟩
          · rw [← hu]
            exact Finset.mem_union_right s hx
          · intro hxs
            exact Finset.disjoint_left.mp hd hxs hx
        · rintro ⟨hxq, hxs⟩
          rw [← hu] at hxq
          exact (Finset.mem_union.mp hxq).resolve_left hxs
      exact False.elim (hne he)
    · simp only [hu, ite_false]
  · intro h
    exact False.elim (h hcompl)

/-- The complete fixed-cardinality Möbius/subset-convolution identity. -/
theorem fixed_cardinality_identity
    (f g : Finset α → ℤ) (q : Finset α) (a b : ℕ)
    (hf : ∀ s, f s ≠ 0 → s.card = a)
    (hg : ∀ v, g v ≠ 0 → v.card = b)
    (hq : q.card = a + b) :
    (∑ t ∈ q.powerset, (-1 : ℤ) ^ (q.card - t.card) *
      (∑ s ∈ t.powerset, f s) * (∑ v ∈ t.powerset, g v)) =
    ∑ s ∈ q.powerset, f s * g (q \ s) := by
  have h := mobius_zeta_product f g q
  rw [unionConvolution_eq_disjointConvolution f g q a b hf hg hq] at h
  simpa only [mobius, zeta, disjointConvolution, mul_assoc] using h

/-- For histogram populations the signed expression is exactly a natural-number
count, embedded into the integers; no positivity of an intermediate box sum is
assumed. -/
theorem fixed_cardinality_identity_nat
    (f g : Finset α → ℕ) (q : Finset α) (a b : ℕ)
    (hf : ∀ s, f s ≠ 0 → s.card = a)
    (hg : ∀ v, g v ≠ 0 → v.card = b)
    (hq : q.card = a + b) :
    (∑ t ∈ q.powerset, (-1 : ℤ) ^ (q.card - t.card) *
      (∑ s ∈ t.powerset, (f s : ℤ)) * (∑ v ∈ t.powerset, (g v : ℤ))) =
    (∑ s ∈ q.powerset, f s * g (q \ s) : ℕ) := by
  have hf' : ∀ s, (f s : ℤ) ≠ 0 → s.card = a := by
    intro s hs
    apply hf s
    intro hz
    apply hs
    simp only [hz, Nat.cast_zero]
  have hg' : ∀ v, (g v : ℤ) ≠ 0 → v.card = b := by
    intro v hv
    apply hg v
    intro hz
    apply hv
    simp only [hz, Nat.cast_zero]
  have hid := fixed_cardinality_identity
    (fun s => (f s : ℤ)) (fun v => (g v : ℤ)) q a b hf' hg' hq
  simpa only [Nat.cast_sum, Nat.cast_mul] using hid

/-! ## Stored partial zeta stages -/

/-- Value after exactly the coordinates in `processed` have been zeta-transformed.
All other coordinates of `u` are still forced to be present. -/
def partialZeta (processed : Finset α) (f : Finset α → ℤ) (u : Finset α) : ℤ :=
  ∑ x ∈ (u ∩ processed).powerset, f ((u \ processed) ∪ x)

/-- One ordinary zeta addition, with the old stage read at both inputs. -/
def zetaStep (a : α) (F : Finset α → ℤ) (u : Finset α) : ℤ :=
  if a ∈ u then F u + F (u.erase a) else F u

theorem partialZeta_empty (f : Finset α → ℤ) (u : Finset α) :
    partialZeta ∅ f u = f u := by
  simp [partialZeta]

theorem partialZeta_all (f : Finset α → ℤ) (u : Finset α) :
    partialZeta u f u = zeta f u := by
  simp [partialZeta, zeta]

/-- The exact update invariant for the ordinary coordinatewise zeta DP. -/
theorem partialZeta_insert (f : Finset α → ℤ) (u processed : Finset α)
    (a : α) (ha : a ∉ processed) :
    partialZeta (insert a processed) f u =
      zetaStep a (partialZeta processed f) u := by
  by_cases hau : a ∈ u
  · have hi : u ∩ insert a processed = insert a (u ∩ processed) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      aesop
    have he : u.erase a ∩ processed = u ∩ processed := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      aesop
    have hd : u.erase a \ processed = u \ insert a processed := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      aesop
    have hterm (x : Finset α) :
        (u \ insert a processed) ∪ insert a x = (u \ processed) ∪ x := by
      ext b
      by_cases hba : b = a
      · subst b
        simp [hau, ha]
      · simp [hba]
    have hai : a ∉ u ∩ processed := by simp [ha]
    rw [partialZeta, hi, Finset.sum_powerset_insert hai]
    simp only [zetaStep, hau, ite_true]
    have hfirst :
        (∑ x ∈ (u ∩ processed).powerset, f ((u \ insert a processed) ∪ x)) =
        partialZeta processed f (u.erase a) := by
      simp only [partialZeta, he, hd]
    have hsecond :
        (∑ x ∈ (u ∩ processed).powerset,
          f ((u \ insert a processed) ∪ insert a x)) =
        partialZeta processed f u := by
      simp only [partialZeta, hterm]
    rw [hfirst, hsecond, add_comm]
  · have hi : u ∩ insert a processed = u ∩ processed := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      aesop
    have hd : u \ insert a processed = u \ processed := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      aesop
    simp only [partialZeta, hi, hd, zetaStep, hau, ite_false]

/-- Functional specification of successive zeta table updates. This definition
states the values of the stages; it makes no claim about their RAM cost. -/
def runZeta : List α → (Finset α → ℤ) → Finset α → ℤ
  | [], f => f
  | a :: coords, f => zetaStep a (runZeta coords f)

theorem runZeta_eq_partialZeta (coords : List α) (hn : coords.Nodup)
    (f : Finset α → ℤ) (u : Finset α) :
    runZeta coords f u = partialZeta coords.toFinset f u := by
  induction coords generalizing u with
  | nil => simp [runZeta, partialZeta]
  | cons a coords ih =>
      have hparts := List.nodup_cons.mp hn
      have hnot : a ∉ coords.toFinset := by simpa using hparts.1
      have heq : runZeta coords f = partialZeta coords.toFinset f := by
        funext v
        exact ih hparts.2 v
      simp only [runZeta, List.toFinset_cons, heq]
      exact (partialZeta_insert f u coords.toFinset a hnot).symm

/-- A forced pre is read from one entry of a stored suffix-zeta stage. -/
theorem partialZeta_forced_prefix
    (f : Finset α → ℤ) (processed s₀ t : Finset α)
    (hs : Disjoint s₀ processed) (ht : t ⊆ processed) :
    partialZeta processed f (s₀ ∪ t) =
      ∑ x ∈ t.powerset, f (s₀ ∪ x) := by
  have hnot : ∀ x ∈ s₀, x ∉ processed := fun x hx hy =>
    Finset.disjoint_left.mp hs hx hy
  have hi : (s₀ ∪ t) ∩ processed = t := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    aesop
  have hd : (s₀ ∪ t) \ processed = s₀ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp⟩
      rcases hx with hxs | hxt
      · exact hxs
      · exact False.elim (hp (ht hxt))
    · intro hx
      exact ⟨Or.inl hx, hnot x hx⟩
  simp only [partialZeta, hi, hd]

/-- Every lookup of the forced-pre formula lies in the stored downset
whenever the total pre-plus-suffix size is at most `mu`. -/
theorem forced_prefix_stays_in_downset
    (s₀ t : Finset α) (mu : ℕ) (h : s₀.card + t.card ≤ mu) :
    (s₀ ∪ t).card ≤ mu := by
  exact (Finset.card_union_le s₀ t).trans h

/-- The ordinary zeta update also reads only from that same downset. -/
theorem zetaStep_stays_in_downset
    (u : Finset α) (a : α) (mu : ℕ) (h : u.card ≤ mu) :
    (u.erase a).card ≤ mu := by
  exact (Finset.card_le_card (Finset.erase_subset a u)).trans h

/-- The original histogram with a fixed pre and a suffix-domain guard. -/
def forcedInput (f : Finset α → ℤ) (pre suffix x : Finset α) : ℤ :=
  if x ⊆ suffix then f (pre ∪ x) else 0

theorem forcedInput_cardinality
    (f : Finset α → ℤ) (pre suffix : Finset α) (a : ℕ)
    (hf : ∀ s, f s ≠ 0 → s.card = a)
    (hd : Disjoint pre suffix) :
    ∀ x, forcedInput f pre suffix x ≠ 0 → x.card = a - pre.card := by
  intro x hx
  have hxs : x ⊆ suffix := by
    by_contra h
    apply hx
    simp only [forcedInput, h, ite_false]
  have hfx : f (pre ∪ x) ≠ 0 := by
    simpa only [forcedInput, hxs, ite_true] using hx
  have hdx : Disjoint pre x := by
    apply Finset.disjoint_left.mpr
    intro b hbp hbx
    exact Finset.disjoint_left.mp hd hbp (hxs hbx)
  have hc := hf (pre ∪ x) hfx
  rw [Finset.card_union_of_disjoint hdx] at hc
  omega

theorem zeta_forcedInput
    (f : Finset α → ℤ) (pre suffix t : Finset α)
    (hd : Disjoint pre suffix) (ht : t ⊆ suffix) :
    zeta (forcedInput f pre suffix) t =
      partialZeta suffix f (pre ∪ t) := by
  rw [partialZeta_forced_prefix f suffix pre t hd ht]
  apply Finset.sum_congr rfl
  intro x hx
  have hxs := (Finset.mem_powerset.mp hx).trans ht
  simp only [forcedInput, hxs, ite_true]

/-- The restricted count used by a reporting query is obtained from the already
stored partial-zeta stages.  No extra restricted transform is postulated. -/
theorem forced_prefix_identity
    (f g : Finset α → ℤ) (prefix₁ prefix₂ suffix q : Finset α) (a b : ℕ)
    (hf : ∀ s, f s ≠ 0 → s.card = a)
    (hg : ∀ v, g v ≠ 0 → v.card = b)
    (hd₁ : Disjoint prefix₁ suffix) (hd₂ : Disjoint prefix₂ suffix)
    (hqs : q ⊆ suffix)
    (hq : q.card = (a - prefix₁.card) + (b - prefix₂.card)) :
    mobius (fun t => partialZeta suffix f (prefix₁ ∪ t) *
      partialZeta suffix g (prefix₂ ∪ t)) q =
    ∑ x ∈ q.powerset, f (prefix₁ ∪ x) * g (prefix₂ ∪ (q \ x)) := by
  let f' := forcedInput f prefix₁ suffix
  let g' := forcedInput g prefix₂ suffix
  have hprod := mobius_zeta_product f' g' q
  rw [unionConvolution_eq_disjointConvolution f' g' q
    (a - prefix₁.card) (b - prefix₂.card)
    (forcedInput_cardinality f prefix₁ suffix a hf hd₁)
    (forcedInput_cardinality g prefix₂ suffix b hg hd₂) hq] at hprod
  calc
    _ = mobius (fun t => zeta f' t * zeta g' t) q := by
      apply mobius_congr
      intro t ht
      rw [zeta_forcedInput f prefix₁ suffix t hd₁ (ht.trans hqs),
        zeta_forcedInput g prefix₂ suffix t hd₂ (ht.trans hqs)]
    _ = disjointConvolution f' g' q := hprod
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxs := (Finset.mem_powerset.mp hx).trans hqs
      have hds : q \ x ⊆ suffix := Finset.sdiff_subset.trans hqs
      simp only [f', g', forcedInput, hxs, hds, ite_true]

/-! ## Prefix reporting mass -/

/-- Weighted mass of one refinement fiber. -/
def fiberMass {β γ : Type*} [DecidableEq γ]
    (domain : Finset β) (label : β → γ) (weight : β → ℕ) (value : γ) : ℕ :=
  ∑ p ∈ domain with label p = value, weight p

/-- Refinement into all allowed next labels preserves the original weighted
mass, including multiplicity. This is a finite-sum identity, not a bound assumed
from the proposed 3SUM algorithm. -/
theorem fiberMass_conservation {β γ : Type*} [DecidableEq γ]
    (domain : Finset β) (labels : Finset γ) (label : β → γ) (weight : β → ℕ)
    (hlabels : ∀ p ∈ domain, label p ∈ labels) :
    (∑ value ∈ labels, fiberMass domain label weight value) =
      ∑ p ∈ domain, weight p := by
  exact Finset.sum_fiberwise_of_maps_to hlabels weight

/-- A positive child has integer mass at least one, so the number of positive
children cannot exceed the parent's mass. -/
theorem positive_fibers_le_mass {β γ : Type*} [DecidableEq γ]
    (domain : Finset β) (labels : Finset γ) (label : β → γ) (weight : β → ℕ)
    (hlabels : ∀ p ∈ domain, label p ∈ labels) :
    (labels.filter (fun value => 0 < fiberMass domain label weight value)).card ≤
      ∑ p ∈ domain, weight p := by
  rw [← fiberMass_conservation domain labels label weight hlabels]
  calc
    _ = ∑ value ∈ labels, if 0 < fiberMass domain label weight value then 1 else 0 := by
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro value hvalue
      split_ifs with h
      · omega
      · exact Nat.zero_le _

/-- Revealing a block means classifying a completion by its intersection with
that block. Summing all resulting subset fibers preserves mass. -/
theorem block_refinement_conservation
    (completions : Finset (Finset α)) (block : Finset α)
    (weight : Finset α → ℕ) :
    (∑ child ∈ block.powerset,
      fiberMass completions (fun s => s ∩ block) weight child) =
      ∑ s ∈ completions, weight s := by
  apply fiberMass_conservation
  intro s hs
  exact Finset.mem_powerset.mpr Finset.inter_subset_right

/-- The algorithm visits only balanced assignments. If every completion has
exactly `h` positions in the next block, the balanced children still partition
all of the weighted mass. -/
theorem balanced_block_refinement_conservation
    (completions : Finset (Finset α)) (block : Finset α) (h : ℕ)
    (weight : Finset α → ℕ)
    (hbalanced : ∀ s ∈ completions, (s ∩ block).card = h) :
    (∑ child ∈ block.powersetCard h,
      fiberMass completions (fun s => s ∩ block) weight child) =
      ∑ s ∈ completions, weight s := by
  apply fiberMass_conservation
  intro s hs
  exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hbalanced s hs⟩

end ThreeSum.Subset
end

section
/-! unit: Submission.ThreeSum.Reporting (from Submission/Submission/ThreeSum/Reporting.lean) -/

/-!
# Executable positive-prefix reporting

The routine enumerates children of the current positive frontier and discards
zero counts. Its correctness interface asks for exact natural prefix counts;
the subset-transform identities supply those counts in the application.
No bound on the cost of obtaining a count is assumed or proved here.
-/

namespace ThreeSum.Reporting

open Finset
open scoped BigOperators

variable {ι α : Type*} [DecidableEq α]

def mass (I : Finset ι) (word : ι → List α) (weight : ι → ℕ)
    (k : ℕ) (pre : List α) : ℕ :=
  Subset.fiberMass I (fun i => (word i).take k) weight pre

theorem mass_pos_iff (I : Finset ι) (word : ι → List α) (weight : ι → ℕ)
    (k : ℕ) (pre : List α) :
    0 < mass I word weight k pre ↔
      ∃ i ∈ I, (word i).take k = pre ∧ 0 < weight i := by
  unfold mass Subset.fiberMass
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hpre⟩, hw⟩
    exact ⟨i, hi, hpre, hw⟩
  · rintro ⟨i, hi, hpre, hw⟩
    exact ⟨i, ⟨hi, hpre⟩, hw⟩

/-- Children are supplied in an explicit order; no choice-based ordering or
advice is used. `query` is the exact-count procedure's value interface. -/
def frontier (children : ℕ → List α) (query : ℕ → List α → ℕ) : ℕ → List (List α)
  | 0 => if 0 < query 0 [] then [[]] else []
  | k + 1 =>
      ((frontier children query k).flatMap fun pre =>
        (children k).map fun x => pre ++ [x]).filter fun pre => 0 < query (k + 1) pre

theorem frontier_lengths (children : ℕ → List α) (query : ℕ → List α → ℕ)
    (k : ℕ) : ∀ pre ∈ frontier children query k, pre.length = k := by
  induction k with
  | zero =>
      intro pre hp
      simp only [frontier] at hp
      split at hp
      · simpa using congrArg List.length (List.mem_singleton.mp hp)
      · cases hp
  | succ k ih =>
      intro pre hp
      obtain ⟨parent, hparent, hpre⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpre
      simp [ih parent hparent]

theorem mem_frontier_iff (I : Finset ι) (word : ι → List α) (weight : ι → ℕ)
    (children : ℕ → List α) (query : ℕ → List α → ℕ) (J k : ℕ)
    (hlen : ∀ i ∈ I, (word i).length = J)
    (hchildren : ∀ i (hi : i ∈ I), ∀ j (hj : j < J),
      (word i)[j]'(by rw [hlen i hi]; exact hj) ∈ children j)
    (hquery : ∀ j ≤ J, ∀ pre, query j pre = mass I word weight j pre)
    (hk : k ≤ J) (pre : List α) :
    pre ∈ frontier children query k ↔ 0 < mass I word weight k pre := by
  induction k generalizing pre with
  | zero =>
      constructor
      · intro hp
        simp only [frontier] at hp
        split at hp
        · have heq := List.mem_singleton.mp hp
          subst pre
          simpa only [hquery 0 (by omega) []] using ‹0 < query 0 []›
        · cases hp
      · intro hm
        obtain ⟨i, hi, hpre, hw⟩ := (mass_pos_iff I word weight 0 pre).mp hm
        have heq : pre = [] := by simpa using hpre.symm
        rw [heq] at hm ⊢
        simp [frontier, hquery 0 (by omega) [], hm]
  | succ k ih =>
      constructor
      · intro hp
        have hpos := (List.mem_filter.mp hp).2
        simpa only [decide_eq_true_eq, hquery (k + 1) hk pre] using hpos
      · intro hm
        obtain ⟨i, hi, hpre, hw⟩ := (mass_pos_iff I word weight (k + 1) pre).mp hm
        have hj : k < J := by omega
        have hlenk : k < (word i).length := by rw [hlen i hi]; exact hj
        have hparentMass : 0 < mass I word weight k ((word i).take k) :=
          (mass_pos_iff I word weight k _).mpr ⟨i, hi, rfl, hw⟩
        have hparent := (ih (by omega) ((word i).take k)).mpr hparentMass
        apply List.mem_filter.mpr
        constructor
        · apply List.mem_flatMap.mpr
          refine ⟨(word i).take k, hparent, ?_⟩
          apply List.mem_map.mpr
          exact ⟨(word i)[k], hchildren i hi k hj,
            (List.take_append_getElem hlenk).trans hpre⟩
        · simpa only [decide_eq_true_eq, hquery (k + 1) hk pre] using hm

theorem frontier_nodup (children : ℕ → List α) (query : ℕ → List α → ℕ)
    (hc : ∀ k, (children k).Nodup) (k : ℕ) : (frontier children query k).Nodup := by
  induction k with
  | zero => unfold frontier; split <;> simp
  | succ k ih =>
      apply List.Nodup.filter
      apply List.nodup_flatMap.mpr
      constructor
      · intro pre hpre
        apply (hc k).map
        intro x y hxy
        exact List.singleton_injective (List.append_cancel_left hxy)
      · apply ih.imp
        intro p q hpq
        apply List.disjoint_left.mpr
        intro t ht hq
        obtain ⟨x, hx, hxt⟩ := List.mem_map.mp ht
        obtain ⟨y, hy, hyt⟩ := List.mem_map.mp hq
        have heq : p ++ [x] = q ++ [y] := hxt.trans hyt.symm
        exact hpq (List.append_inj_left' heq (by rfl))

/-- The list is precisely the positive fibers, so its size is bounded by
the root mass, even if different raw incidences have the same value. -/
theorem frontier_length_le_mass (I : Finset ι) (word : ι → List α) (weight : ι → ℕ)
    (children : ℕ → List α) (query : ℕ → List α → ℕ) (J k : ℕ)
    (hlen : ∀ i ∈ I, (word i).length = J)
    (hchildren : ∀ i (hi : i ∈ I), ∀ j (hj : j < J),
      (word i)[j]'(by rw [hlen i hi]; exact hj) ∈ children j)
    (hquery : ∀ j ≤ J, ∀ pre, query j pre = mass I word weight j pre)
    (hc : ∀ k, (children k).Nodup) (hk : k ≤ J) :
    (frontier children query k).length ≤ ∑ i ∈ I, weight i := by
  classical
  let labels := I.image fun i => (word i).take k
  have heq : (frontier children query k).toFinset =
      labels.filter (fun pre => 0 < mass I word weight k pre) := by
    ext pre
    rw [List.mem_toFinset, mem_frontier_iff I word weight children query J k
      hlen hchildren hquery hk, mem_filter]
    constructor
    · intro h
      obtain ⟨i, hi, hpre, hw⟩ := (mass_pos_iff I word weight k pre).mp h
      exact ⟨mem_image.mpr ⟨i, hi, hpre⟩, h⟩
    · exact And.right
  have hcount := Subset.positive_fibers_le_mass I labels
    (fun i => (word i).take k) weight (fun i hi => mem_image.mpr ⟨i, hi, rfl⟩)
  change (labels.filter (fun pre => 0 < mass I word weight k pre)).card ≤ _ at hcount
  rw [← heq, List.toFinset_card_of_nodup (frontier_nodup children query hc k)] at hcount
  exact hcount

/-- The actual candidate list formed at one level contains exactly one
entry per parent/child pair, before zero-count pruning. -/
theorem generated_candidates_length (parents : List (List α)) (children : List α) :
    (parents.flatMap fun pre => children.map fun x => pre ++ [x]).length =
      parents.length * children.length := by
  induction parents with
  | nil => simp
  | cons pre parents ih => simp [ih, Nat.add_mul, Nat.add_comm]

end ThreeSum.Reporting
end

section
/-! unit: Submission.ThreeSum.RawReporting (from Submission/Submission/ThreeSum/RawReporting.lean) -/

/-!
# Positive-prefix reporting for concrete guarded incidences

The band triple is fixed by the input index sets and offset passed to this
module. Its wanted queries retain the original A index, signed lift and
full output tuple, including every chosen-map occurrence. Children are
the balanced subsets of the next output block, in deterministic colex order.
-/

namespace ThreeSum.RawReporting

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences

private def colexEmbedding (L : ℕ) : Finset (Fin L) ↪ Colex (Finset (Fin L)) :=
  ⟨toColex, fun _ _ h => h⟩

/-- A deterministic ordering of exactly the balanced child subsets. -/
def childList {L : ℕ} (Q : Finset (Fin L)) (h : ℕ) : List (Finset (Fin L)) :=
  (((Q.powersetCard h).map (colexEmbedding L)).sort (· ≤ ·)).map ofColex

theorem mem_childList {L h : ℕ} {Q S : Finset (Fin L)} :
    S ∈ childList Q h ↔ S ∈ Q.powersetCard h := by
  constructor
  · intro hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨s, hsLayer, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp hc)
    exact hsLayer
  · intro hs
    apply List.mem_map.mpr
    refine ⟨toColex S, ?_, rfl⟩
    apply (Finset.mem_sort _).mpr
    exact Finset.mem_map.mpr ⟨S, hs, rfl⟩

theorem childList_nodup {L : ℕ} (Q : Finset (Fin L)) (h : ℕ) :
    (childList Q h).Nodup :=
  (Finset.sort_nodup _ _).map (fun _ _ h => h)

theorem childList_length {L : ℕ} (Q : Finset (Fin L)) (h : ℕ) :
    (childList Q h).length = Q.card.choose h := by
  simp only [childList, List.length_map, Finset.length_sort,
    Finset.card_map, Finset.card_powersetCard]

def children {h J : ℕ} (q : GlobalOutput h J) (k : ℕ) : List (Finset (Fin (512 * h))) :=
  if hk : k < J then childList (q ⟨k, hk⟩).2.val h else []

theorem children_nodup {h J : ℕ} (q : GlobalOutput h J) (k : ℕ) :
    (children q k).Nodup := by
  unfold children
  split
  · exact childList_nodup _ _
  · exact List.nodup_nil

theorem children_length {h J k : ℕ} (q : GlobalOutput h J) (hk : k < J) :
    (children q k).length = groupSize h := by
  rw [children, dif_pos hk, childList_length]
  have hc := LayerCounts.mem_vertices.mp (q ⟨k, hk⟩).2.property
  simp only [hc, groupSize]

def partitionWord {h J : ℕ} (t : ChoiceTuple h J) : List (Finset (Fin (512 * h))) :=
  List.ofFn fun i => (edge (t i)).val.1

theorem partitionWord_length {h J : ℕ} (t : ChoiceTuple h J) : (partitionWord t).length = J :=
  List.length_ofFn

instance outputBlockDecidableEq (h : ℕ) : DecidableEq (OutputBlock h) := inferInstance
instance globalOutputDecidableEq (h J : ℕ) : DecidableEq (GlobalOutput h J) :=
  Fintype.decidablePiFintype

abbrev Wanted (h J : ℕ) (α : Type*) := α × (Fin 3 × GlobalOutput h J)

instance wantedDecidableEq (h J : ℕ) (α : Type*) [DecidableEq α] :
    DecidableEq (Wanted h J α) := inferInstance

def wantedOf {h J : ℕ} {α β γ : Type*} (r : RawItem h J α β γ) : Wanted h J α :=
  (r.1.1, (r.2.2, tupleOutput r.2.1))

def word {h J : ℕ} {α β γ : Type*} (r : RawItem h J α β γ) := partitionWord r.2.1

section FixedBand

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def domain {h J : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α) :=
  I.filter fun r => wantedOf r = w

def prefixQuery {h J : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) : ℕ :=
  Reporting.mass (domain I w) word (fun _ => 1) k pre

def frontier {h J : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (k : ℕ) : List (List (Finset (Fin (512 * h)))) :=
  Reporting.frontier (children w.2.2) (prefixQuery I w) k

theorem word_children {h J : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (r : RawItem h J α β γ) (hr : r ∈ domain I w) (j : ℕ) (hj : j < J) :
    (word r)[j]'(by rw [word, partitionWord_length]; exact hj) ∈ children w.2.2 j := by
  have hw := (Finset.mem_filter.mp hr).2
  have hq : tupleOutput r.2.1 = w.2.2 := congrArg (fun x => x.2.2) hw
  have hi := congrFun hq ⟨j, hj⟩
  have hQ : output (edge (r.2.1 ⟨j, hj⟩)) = (w.2.2 ⟨j, hj⟩).2.val :=
    congrArg (fun x => x.2.val) hi
  rw [children, dif_pos hj]
  apply mem_childList.mpr
  simp only [word, partitionWord, List.getElem_ofFn]
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, (edge_data _).1⟩
  rw [← hQ]
  exact Finset.subset_union_left

theorem mem_frontier_iff {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k ≤ J) (pre : List (Finset (Fin (512 * h)))) :
    pre ∈ frontier I w k ↔ ∃ r ∈ I, wantedOf r = w ∧ (word r).take k = pre := by
  rw [frontier, Reporting.mem_frontier_iff (domain I w) word (fun _ => 1)
    (children w.2.2) (prefixQuery I w) J k
    (fun r _ => partitionWord_length r.2.1) (word_children I w)
    (fun _ _ _ => rfl) hk]
  rw [Reporting.mass_pos_iff]
  simp only [domain, Finset.mem_filter, Nat.lt_one_iff, and_true]
  constructor
  · rintro ⟨r, ⟨hr, hw⟩, hp⟩
    exact ⟨r, hr, hw, hp⟩
  · rintro ⟨r, hr, hw, hp⟩
    exact ⟨r, ⟨hr, hw⟩, hp⟩

theorem frontier_length_le_domain {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k ≤ J) : (frontier I w k).length ≤ (domain I w).card := by
  have h := Reporting.frontier_length_le_mass (domain I w) word (fun _ => 1)
    (children w.2.2) (prefixQuery I w) J k
    (fun r _ => partitionWord_length r.2.1) (word_children I w)
    (fun _ _ _ => rfl) (children_nodup w.2.2) hk
  simpa only [frontier, Finset.sum_const, smul_eq_mul, mul_one] using h

/-- Summing all wanted-query frontiers still costs at most the original raw
mass at a fixed depth: wanted labels form disjoint raw fibers. -/
theorem total_frontier_length_le_raw_card {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (hk : k ≤ J) : (∑ w : Wanted h J α, (frontier I w k).length) ≤ I.card := by
  calc
    _ ≤ ∑ w : Wanted h J α, (domain I w).card := by
      apply Finset.sum_le_sum
      intro w _
      exact frontier_length_le_domain I w hk
    _ = _ := by
      symm
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem raw_word_reported {h J : ℕ} (I : Finset (RawItem h J α β γ))
    (r : RawItem h J α β γ) (hr : r ∈ I) :
    word r ∈ frontier I (wantedOf r) J := by
  apply (mem_frontier_iff I (wantedOf r) le_rfl (word r)).mpr
  refine ⟨r, hr, rfl, ?_⟩
  simpa only [word, partitionWord_length] using (List.take_length (l := word r))

theorem true_original_reported {h J : ℕ} {P d : ℤ}
    (T : Finset (Original α β γ)) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (hh : 0 < h) (hP : 0 < P) (t : Original α β γ) (ht : t ∈ T)
    (he : difference a b c t = 0) :
    ∃ r ∈ rawOn h J P d T a b c, r.1 = t ∧
      word r ∈ frontier (rawOn h J P d T a b c) (wantedOf r) J := by
  obtain ⟨r, hr, hrt⟩ := raw_true_triple_complete hh hP ht he
  exact ⟨r, hr, hrt, raw_word_reported _ r hr⟩

theorem total_frontier_length_le_rawMass {h J k : ℕ} (P d : ℤ)
    (T : Finset (Original α β γ)) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (hk : k ≤ J) :
    (∑ w : Wanted h J α, (frontier (rawOn h J P d T a b c) w k).length) ≤
      rawMass h J P d T a b c :=
  total_frontier_length_le_raw_card _ hk

end FixedBand

end ThreeSum.RawReporting
end

section
/-! unit: Submission.ThreeSum.RawPrefixCounts (from Submission/Submission/ThreeSum/RawPrefixCounts.lean) -/

/-!
# Exact bucket products at a wanted reporting prefix

The raw fiber used by the reporting theorem is here expanded into independently
counted B and C buckets. The wanted query fixes its original A index, lift,
and all chosen-map occurrences and output subsets.
-/

namespace ThreeSum.RawPrefixCounts

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding RawIncidences RawReporting

section Indices

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def prefixItems {h J : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) :=
  (domain I w).filter fun r => (word r).take k = pre

theorem prefixQuery_eq_card {h J : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (k : ℕ) (pre : List (Finset (Fin (512 * h)))) :
    prefixQuery I w k pre = (prefixItems I w k pre).card := by
  simp only [prefixQuery, Reporting.mass, Subset.fiberMass, prefixItems,
    Finset.sum_const, smul_eq_mul, mul_one]

def compatiblePairs {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (t : ChoiceTuple h J) :=
  (B ×ˢ C).filter fun p => globalModulus h J ∣ b p.1 % P - tupleLeft t ∧
    globalModulus h J ∣ c p.2 % P + d - tupleRight t

def completions {h J : ℕ} (q : GlobalOutput h J) (k : ℕ)
    (pre : List (Finset (Fin (512 * h)))) : Finset (ChoiceTuple h J) :=
  Finset.univ.filter fun t => tupleOutput t = q ∧ (partitionWord t).take k = pre

private def pack {h J : ℕ} (w : Wanted h J α)
    (s : Σ _t : ChoiceTuple h J, β × γ) : RawItem h J α β γ :=
  ⟨(w.1, s.2), (s.1, w.2.1)⟩

private theorem pack_injective {h J : ℕ} (w : Wanted h J α) :
    Function.Injective (pack (β := β) (γ := γ) w) := by
  intro s t he
  apply Sigma.ext
  · exact congrArg (fun r => r.2.1) he
  · exact heq_of_eq (congrArg (fun r => r.1.2) he)

private theorem pack_unpack {h J : ℕ} (w : Wanted h J α) (r : RawItem h J α β γ)
    (hw : wantedOf r = w) : pack w ⟨r.2.1, r.1.2⟩ = r := by
  rw [← hw]
  rfl

private theorem pack_mem_prefixItems {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h))))
    (s : Σ _t : ChoiceTuple h J, β × γ) :
    pack w s ∈ prefixItems (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre ↔
      (w.1 ∈ A ∧ globalModulus h J ∣
        (a w.1 % P + lift w.2.1 * P + d) - globalKey w.2.2) ∧
      s.1 ∈ completions w.2.2 k pre ∧ s.2 ∈ compatiblePairs P d B C b c s.1 := by
  constructor
  · intro hr
    obtain ⟨hd, hpre⟩ := Finset.mem_filter.mp hr
    obtain ⟨hraw, hw⟩ := Finset.mem_filter.mp hd
    obtain ⟨hm, hrep, hkey⟩ := (mem_rawOn.mp hraw).imp_right mem_witnesses.mp
    have hq : tupleOutput s.1 = w.2.2 := congrArg (fun z => z.2.2) hw
    have hke : tupleKey s.1 = globalKey w.2.2 := congrArg globalKey hq
    have hpair := (tuple_mem_representations s.1 (b s.2.1 % P)
      (c s.2.2 % P + d)).mp hrep
    have hm' : w.1 ∈ A ∧ s.2 ∈ B ×ˢ C := Finset.mem_product.mp hm
    refine ⟨⟨hm'.1, ?_⟩, ?_, ?_⟩
    · simpa only [pack, hke] using hkey
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hpre⟩
    · exact Finset.mem_filter.mpr ⟨hm'.2, hpair⟩
  · rintro ⟨⟨ha, hkey⟩, ht, hp⟩
    obtain ⟨_, hq, hpre⟩ := Finset.mem_filter.mp ht
    obtain ⟨hm, hpair⟩ := Finset.mem_filter.mp hp
    have hke : tupleKey s.1 = globalKey w.2.2 := congrArg globalKey hq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hpre⟩
    · apply mem_rawOn.mpr
      refine ⟨Finset.mem_product.mpr ⟨ha, hm⟩, mem_witnesses.mpr ⟨?_, ?_⟩⟩
      · exact (tuple_mem_representations s.1 _ _).mpr hpair
      · simpa only [pack, hke] using hkey
    · exact Prod.ext rfl (Prod.ext rfl hq)

/-- The query first checks the fixed A key. Its remaining natural mass is
exactly a sum of products of the original-index B and C bucket sizes. -/
def bucketPrefixMass {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) : ℕ :=
  if w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % P + lift w.2.1 * P + d) - globalKey w.2.2 then
    ∑ t ∈ completions w.2.2 k pre, leftBucket P B b t * rightBucket P d C c t
  else 0

theorem prefixQuery_eq_bucketPrefixMass {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) :
    prefixQuery (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre =
      bucketPrefixMass P d A B C a b c w k pre := by
  rw [prefixQuery_eq_card, bucketPrefixMass]
  split
  next hguard =>
    let pairs := (completions w.2.2 k pre).sigma fun t => compatiblePairs P d B C b c t
    have he : pairs.card =
        (prefixItems (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre).card := by
      apply Finset.card_bij (fun s _ => pack w s)
      · intro s hs
        exact (pack_mem_prefixItems P d A B C a b c w k pre s).mpr
          ⟨hguard, (Finset.mem_sigma.mp hs).1, (Finset.mem_sigma.mp hs).2⟩
      · intro s _ t _ he
        exact pack_injective w he
      · intro r hr
        have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        let s : Σ _t : ChoiceTuple h J, β × γ := ⟨r.2.1, r.1.2⟩
        have he : pack w s = r := pack_unpack w r hw
        refine ⟨s, ?_, he⟩
        have hs := (pack_mem_prefixItems P d A B C a b c w k pre s).mp (he ▸ hr)
        exact Finset.mem_sigma.mpr hs.2
    rw [← he, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro t _
    exact (bucket_product_eq_card P d B C b c t).symm
  next hguard =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have he := pack_unpack w r hw
    have hs := (pack_mem_prefixItems P d A B C a b c w k pre ⟨r.2.1, r.1.2⟩).mp
      (he ▸ hr)
    exact hguard hs.1

end Indices

end ThreeSum.RawPrefixCounts
end

section
/-! unit: Submission.ThreeSum.BlockEncoding (from Submission/Submission/ThreeSum/BlockEncoding.lean) -/

/-!
# Independent trimmed endpoint histograms on the flattened block ground set

A histogram only inspects one endpoint and the occurrence vector. Its support
is exactly on independently retained balanced block subsets. Compatible
opposite endpoints reconstruct an actual retained choice tuple.
-/

namespace ThreeSum.BlockEncoding

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences BlockRows

abbrev Occurrences (h J : ℕ) := Fin J → Occurrence h

def outputOccurrences {h J : ℕ} (q : GlobalOutput h J) : Occurrences h J := fun i => (q i).1

def leftSubset {h J : ℕ} (t : ChoiceTuple h J) : Finset (Coord J (512 * h)) :=
  flat fun i => (edge (t i)).val.1

def rightSubset {h J : ℕ} (t : ChoiceTuple h J) : Finset (Coord J (512 * h)) :=
  flat fun i => (edge (t i)).val.2

def outputSubset {h J : ℕ} (q : GlobalOutput h J) : Finset (Coord J (512 * h)) :=
  flat fun i => (q i).2.val

@[simp] theorem row_leftSubset {h J : ℕ} (t : ChoiceTuple h J) (i : Fin J) :
    row (leftSubset t) i = (edge (t i)).val.1 := row_flat _ _

@[simp] theorem row_rightSubset {h J : ℕ} (t : ChoiceTuple h J) (i : Fin J) :
    row (rightSubset t) i = (edge (t i)).val.2 := row_flat _ _

@[simp] theorem row_outputSubset {h J : ℕ} (q : GlobalOutput h J) (i : Fin J) :
    row (outputSubset q) i = (q i).2.val := row_flat _ _

theorem leftSubset_card {h J : ℕ} (t : ChoiceTuple h J) :
    (leftSubset t).card = J * h := flat_card_of_balance _ (fun i => (edge_data (edge (t i))).1)

theorem rightSubset_card {h J : ℕ} (t : ChoiceTuple h J) :
    (rightSubset t).card = J * h :=
  flat_card_of_balance _ (fun i => (edge_data (edge (t i))).2.1)

theorem outputSubset_card {h J : ℕ} (q : GlobalOutput h J) :
    (outputSubset q).card = J * (2 * h) :=
  flat_card_of_balance _ (fun i => LayerCounts.mem_vertices.mp (q i).2.property)

theorem leftSubset_disjoint_right {h J : ℕ} (t : ChoiceTuple h J) :
    Disjoint (leftSubset t) (rightSubset t) := by
  apply Finset.disjoint_left.mpr
  intro ⟨i, x⟩ hL hR
  exact Finset.disjoint_left.mp (edge_data (edge (t i))).2.2
    (mem_flat.mp hL) (mem_flat.mp hR)

theorem leftSubset_union_right {h J : ℕ} (t : ChoiceTuple h J) :
    leftSubset t ∪ rightSubset t = outputSubset (tupleOutput t) := by
  ext ⟨i, x⟩
  simp only [Finset.mem_union, leftSubset, rightSubset, outputSubset, mem_flat,
    tupleOutput, blockOfChoice, output]

theorem rightSubset_eq_sdiff {h J : ℕ} (t : ChoiceTuple h J) :
    rightSubset t = outputSubset (tupleOutput t) \ leftSubset t := by
  rw [← leftSubset_union_right]
  have hd := Finset.disjoint_left.mp (leftSubset_disjoint_right t)
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  aesop

/-- The occurrence and union tuple together with the left subset determine
both endpoints, including all schedule multiplicity tags. -/
theorem tuple_eq_of_output_leftSubset {h J : ℕ} {s t : ChoiceTuple h J}
    (hq : tupleOutput s = tupleOutput t) (hL : leftSubset s = leftSubset t) : s = t := by
  have hR : rightSubset s = rightSubset t := by
    rw [rightSubset_eq_sdiff, rightSubset_eq_sdiff, hq, hL]
  funext i
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun q => (q i).1) hq
  · apply Subtype.ext
    exact Prod.ext (by simpa only [row_leftSubset, edge] using congrArg (fun S => row S i) hL)
      (by simpa only [row_rightSubset, edge] using congrArg (fun S => row S i) hR)

def LeftAllowed {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) : Prop :=
  ∀ i, (row S i).card = h ∧
    HashFamily.bucketSize (leftVertices (512 * h) h) (mapAt h (o i))
      (HashFamily.hashValue (mapAt h (o i)) (leftWord (row S i))) ≤ localBucketCap h

def RightAllowed {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) : Prop :=
  ∀ i, (row S i).card = h ∧
    HashFamily.bucketSize (rightVertices (512 * h) h) (mapAt h (o i))
      (HashFamily.hashValue (mapAt h (o i)) (rightWord (row S i))) ≤ localBucketCap h

instance {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) :
    Decidable (LeftAllowed o S) := by unfold LeftAllowed; infer_instance

instance {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) :
    Decidable (RightAllowed o S) := by unfold RightAllowed; infer_instance

def endpointLeft {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) : ℤ :=
  Radix.positionalHash (localPrime h) id
    (List.ofFn fun i => rawHash (mapAt h (o i)) (leftWord (row S i)))

def endpointRight {h J : ℕ} (o : Occurrences h J) (S : Finset (Coord J (512 * h))) : ℤ :=
  Radix.positionalHash (localPrime h) id
    (List.ofFn fun i => rawHash (mapAt h (o i)) (rightWord (row S i)))

private theorem positionalHash_map {α β : Type*} (p : ℤ) (f : α → β) (g : β → ℤ)
    (xs : List α) : Radix.positionalHash p g (xs.map f) =
      Radix.positionalHash p (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Radix.positionalHash, ih]

theorem leftAllowed_choice {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : LeftAllowed (outputOccurrences q) (leftSubset t) := by
  intro i
  have ho : occurrence (t i) = outputOccurrences q i := congrArg (fun q => (q i).1) hq
  refine ⟨by simpa only [row_leftSubset] using (edge_data (edge (t i))).1, ?_⟩
  have hs := (retained_survives (t i)).1
  simpa only [row_leftSubset, left, ho] using hs

theorem rightAllowed_choice {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : RightAllowed (outputOccurrences q) (rightSubset t) := by
  intro i
  have ho : occurrence (t i) = outputOccurrences q i := congrArg (fun q => (q i).1) hq
  refine ⟨by simpa only [row_rightSubset] using (edge_data (edge (t i))).2.1, ?_⟩
  have hs := (retained_survives (t i)).2
  simpa only [row_rightSubset, right, ho] using hs

theorem endpointLeft_choice {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : endpointLeft (outputOccurrences q) (leftSubset t) = tupleLeft t := by
  have hl : (List.ofFn fun i => rawHash (mapAt h (outputOccurrences q i))
      (leftWord (row (leftSubset t) i))) = (List.ofFn t).map rawLeft := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have ho : occurrence (t i) = outputOccurrences q i := congrArg (fun q => (q i).1) hq
    simp only [Function.comp_apply, row_leftSubset, rawLeft, left, ho]
  rw [endpointLeft, hl, positionalHash_map]
  rfl

theorem endpointRight_choice {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : endpointRight (outputOccurrences q) (rightSubset t) = tupleRight t := by
  have hl : (List.ofFn fun i => rawHash (mapAt h (outputOccurrences q i))
      (rightWord (row (rightSubset t) i))) = (List.ofFn t).map rawRight := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have ho : occurrence (t i) = outputOccurrences q i := congrArg (fun q => (q i).1) hq
    simp only [Function.comp_apply, row_rightSubset, rawRight, right, ho]
  rw [endpointRight, hl, positionalHash_map]
  rfl

/-- Actual retained pairs can be reconstructed from independently trimmed
opposite block subsets. No shared-edge trimming premise is required. -/
def fromSubsets {h J : ℕ} (o : Occurrences h J) (S V : Finset (Coord J (512 * h)))
    (hS : LeftAllowed o S) (hV : RightAllowed o V) (hd : Disjoint S V) : ChoiceTuple h J :=
  fun i => ⟨(o i, ⟨(row S i, row V i), LayerCounts.mem_edgeSet.mpr
    ⟨(hS i).1, (hV i).1, Finset.disjoint_left.mpr (fun _ hx hy =>
      Finset.disjoint_left.mp hd (mem_row.mp hx) (mem_row.mp hy))⟩⟩),
    ⟨(hS i).2, (hV i).2⟩⟩

@[simp] theorem leftSubset_fromSubsets {h J : ℕ} (o : Occurrences h J)
    (S V : Finset (Coord J (512 * h))) (hS : LeftAllowed o S)
    (hV : RightAllowed o V) (hd : Disjoint S V) :
    leftSubset (fromSubsets o S V hS hV hd) = S := flat_row S

@[simp] theorem rightSubset_fromSubsets {h J : ℕ} (o : Occurrences h J)
    (S V : Finset (Coord J (512 * h))) (hS : LeftAllowed o S)
    (hV : RightAllowed o V) (hd : Disjoint S V) :
    rightSubset (fromSubsets o S V hS hV hd) = V := flat_row V

theorem output_fromSubsets {h J : ℕ} (q : GlobalOutput h J)
    (S V : Finset (Coord J (512 * h))) (hS : LeftAllowed (outputOccurrences q) S)
    (hV : RightAllowed (outputOccurrences q) V) (hd : Disjoint S V)
    (hu : S ∪ V = outputSubset q) :
    tupleOutput (fromSubsets (outputOccurrences q) S V hS hV hd) = q := by
  funext i
  dsimp only [tupleOutput, blockOfChoice, fromSubsets, occurrence, edge]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simpa only [row_union, row_outputSubset, output] using congrArg (fun S => row S i) hu

section Histograms

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

def leftWeights {h J : ℕ} (o : Occurrences h J) (P : ℤ) (B : Finset β) (b : β → ℤ)
    (S : Finset (Coord J (512 * h))) : ℕ :=
  if LeftAllowed o S then
    ∑ j ∈ B, if globalModulus h J ∣ b j % P - endpointLeft o S then 1 else 0
  else 0

def rightWeights {h J : ℕ} (o : Occurrences h J) (P d : ℤ) (C : Finset γ) (c : γ → ℤ)
    (V : Finset (Coord J (512 * h))) : ℕ :=
  if RightAllowed o V then
    ∑ j ∈ C, if globalModulus h J ∣ c j % P + d - endpointRight o V then 1 else 0
  else 0

theorem leftWeights_cardinality {h J : ℕ} (o : Occurrences h J) (P : ℤ)
    (B : Finset β) (b : β → ℤ) (S : Finset (Coord J (512 * h)))
    (hS : (leftWeights o P B b S : ℤ) ≠ 0) : S.card = J * h := by
  have ha : LeftAllowed o S := by
    by_contra hn
    exact hS (by simp only [leftWeights, hn, ite_false, Nat.cast_zero])
  exact card_of_balanced_rows S (fun i => (ha i).1)

theorem rightWeights_cardinality {h J : ℕ} (o : Occurrences h J) (P d : ℤ)
    (C : Finset γ) (c : γ → ℤ) (V : Finset (Coord J (512 * h)))
    (hV : (rightWeights o P d C c V : ℤ) ≠ 0) : V.card = J * h := by
  have ha : RightAllowed o V := by
    by_contra hn
    exact hV (by simp only [rightWeights, hn, ite_false, Nat.cast_zero])
  exact card_of_balanced_rows V (fun i => (ha i).1)

theorem leftWeights_choice {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ)
    (t : ChoiceTuple h J) (q : GlobalOutput h J) (hq : tupleOutput t = q) :
    leftWeights (outputOccurrences q) P B b (leftSubset t) = leftBucket P B b t := by
  simp only [leftWeights, leftAllowed_choice t q hq, ite_true, endpointLeft_choice t q hq,
    leftBucket]

theorem rightWeights_choice {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ)
    (t : ChoiceTuple h J) (q : GlobalOutput h J) (hq : tupleOutput t = q) :
    rightWeights (outputOccurrences q) P d C c (rightSubset t) = rightBucket P d C c t := by
  simp only [rightWeights, rightAllowed_choice t q hq, ite_true, endpointRight_choice t q hq,
    rightBucket]

end Histograms

end ThreeSum.BlockEncoding
end

section
/-! unit: Submission.ThreeSum.BlockIndex (from Submission/Submission/ThreeSum/BlockIndex.lean) -/

/-!
# Explicit row-major encoding of the block ground set

Block coordinates are numbered by `block * width + coordinate`. The
equivalence connects compact machine-mask tables on `Fin (J*L)` with the
sigma-typed block sets in the reporting proof. Flattened one-hot coefficients
already include their positional radix factors.
-/

namespace ThreeSum.BlockIndex

open Finset BlockRows BlockEncoding GlobalEncoding LocalHashMoments LocalCoverBounds
open scoped BigOperators

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

def coordEquiv (J L : ℕ) : Coord J L ≃ Fin (J*L) :=
  (Equiv.sigmaEquivProd (Fin J) (Fin L)).trans finProdFinEquiv

@[simp] theorem coordEquiv_val {J L : ℕ} (i : Fin J) (x : Fin L) :
    (coordEquiv J L ⟨i,x⟩).val = i.val*L+x.val := by
  simp [coordEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def indexSet {J L : ℕ} (S : Finset (Coord J L)) : Finset (Fin (J*L)) :=
  S.map (coordEquiv J L).toEmbedding

def unindexSet {J L : ℕ} (S : Finset (Fin (J*L))) : Finset (Coord J L) :=
  S.map (coordEquiv J L).symm.toEmbedding

@[simp] theorem mem_indexSet {J L : ℕ} (S : Finset (Coord J L)) (c : Coord J L) :
    coordEquiv J L c ∈ indexSet S ↔ c ∈ S := by
  simp [indexSet]

@[simp] theorem indexSet_card {J L : ℕ} (S : Finset (Coord J L)) :
    (indexSet S).card = S.card := Finset.card_map _

@[simp] theorem unindex_index {J L : ℕ} (S : Finset (Coord J L)) :
    unindexSet (indexSet S) = S := by
  ext c
  simp [unindexSet,indexSet]

@[simp] theorem index_unindex {J L : ℕ} (S : Finset (Fin (J*L))) :
    indexSet (unindexSet (J := J) (L := L) S) = S := by
  ext c
  simp [unindexSet,indexSet]

theorem indexSet_injective (J L : ℕ) : Function.Injective (@indexSet J L) :=
  Finset.map_injective _

@[simp] theorem indexSet_subset {J L : ℕ} (S T : Finset (Coord J L)) :
    indexSet S ⊆ indexSet T ↔ S ⊆ T := by
  simp [indexSet]

@[simp] theorem indexSet_union {J L : ℕ} (S T : Finset (Coord J L)) :
    indexSet (S∪T) = indexSet S ∪ indexSet T := by
  exact Finset.map_union S T

theorem eval_indexSet {J L : ℕ} (S : Finset (Coord J L))
    (w0 w1 : Coord J L → ℕ) :
    OneHotMask.eval (OneHotMask.extend (w0 ∘ (coordEquiv J L).symm))
      (OneHotMask.extend (w1 ∘ (coordEquiv J L).symm))
      (J*L) (SubsetAddress.subsetMask (indexSet S)) =
      ∑ c : Coord J L, if c ∈ S then w1 c else w0 c := by
  rw [OneHotMask.eval_subsetMask]
  rw [← (coordEquiv J L).sum_comp
    (fun i => if i ∈ indexSet S then (w1 ∘ (coordEquiv J L).symm) i
      else (w0 ∘ (coordEquiv J L).symm) i)]
  apply sum_congr rfl
  intro c _
  simp only [Function.comp_apply, Equiv.symm_apply_apply, mem_indexSet]

theorem positionalHash_ofFn (p : ℤ) {J : ℕ} (f : Fin J → ℤ) :
    Radix.positionalHash p id (List.ofFn f) = ∑ i : Fin J, p^i.val * f i := by
  induction J with
  | zero => simp [Radix.positionalHash]
  | succ J ih =>
    simp only [List.ofFn_succ,Radix.positionalHash, id_eq,ih,
      Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

def coefficient {h J : ℕ} (o : Occurrences h J) (b : Bool)
    (c : Coord J (512*h)) : ℕ :=
  localPrime h ^ c.1.val * (mapAt h (o c.1) (c.2,b)).val

def maskHash {h J : ℕ} (o : Occurrences h J) (flip : Bool)
    (S : Finset (Coord J (512*h))) : ℕ :=
  OneHotMask.eval
    (OneHotMask.extend (coefficient o flip ∘ (coordEquiv J (512*h)).symm))
    (OneHotMask.extend (coefficient o (!flip) ∘ (coordEquiv J (512*h)).symm))
    (J*(512*h)) (SubsetAddress.subsetMask (indexSet S))

theorem maskHash_left {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) :
    (maskHash o false S : ℤ) = endpointLeft o S := by
  unfold maskHash
  rw [eval_indexSet]
  unfold endpointLeft
  rw [positionalHash_ofFn]
  push_cast
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  unfold rawHash
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : Sigma.mk i x ∈ S
  · simp [coefficient,LocalGraph.leftWord,mem_row,hx]
  · simp [coefficient,LocalGraph.leftWord,mem_row,hx]

theorem maskHash_right {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) :
    (maskHash o true S : ℤ) = endpointRight o S := by
  unfold maskHash
  rw [eval_indexSet]
  unfold endpointRight
  rw [positionalHash_ofFn]
  push_cast
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  unfold rawHash
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : Sigma.mk i x ∈ S
  · simp [coefficient,LocalGraph.rightWord,mem_row,hx]
  · simp [coefficient,LocalGraph.rightWord,mem_row,hx]

end ThreeSum.BlockIndex
end

section
/-! unit: Submission.ThreeSum.LightBlockCoefficients (from Submission/Submission/ThreeSum/LightBlockCoefficients.lean) -/

/-!
# Constructing the positional one-hot coefficient arrays

The program reads one map occurrence per block. It copies both symbol rows
of that map and multiplies them by the block's radix power. The powers are
built internally. All original map and occurrence data are preserved.
-/

namespace ThreeSum.LightBlockCoefficients

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {lim : Limits} {P : Program}

def Powers (μ : ℕ → ℤ) (work J p : ℕ) : Prop :=
  ∀ i ≤ J, μ (work+i) = ((p^i : ℕ) : ℤ)

def Rows (μ : ℕ → ℤ) (dst0 dst1 L p : ℕ) (sel : ℕ → ℕ)
    (w0 w1 : ℕ → ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ a < j, ∀ i < L,
    μ (dst0+a*L+i) = ((p^a*w0 (sel a) i : ℕ) : ℤ) ∧
    μ (dst1+a*L+i) = ((p^a*w1 (sel a) i : ℕ) : ℤ)

def roundBody (pScale : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 1 )) ( M ((Expr.op Op.add (v 3 ) ( v 8)))))))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 5 ) ( (Expr.op Op.mul (v 8 ) ( v 1))))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (v 8 ) ( v 1))))) ) (Stmt.seq (
  .call pScale [v 9,v 10,v 1,M ((Expr.op Op.add (v 7 ) ( v 8)))] 12 ) (
  .call pScale [(Expr.op Op.add (v 9 ) ( v 1)),v 11,v 1,M ((Expr.op Op.add (v 7 ) ( v 8)))] 13
)))))

/-- Arguments: number of blocks, block width, radix, occurrence array,
map-coefficient array, output-zero row, output-one row, scratch. -/
def body (pPowers pScale : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 7,(Expr.op Op.add (v 0 ) ( k 1)),v 2] 8 ) (
  .for 8 (v 0) (roundBody pScale)
))

def roundTime (L : ℕ) : ℕ := 2*LightScaleArray.time L+100
def time (J L : ℕ) : ℕ := powTableTime (J+1)+J*(roundTime L+20)+100
def word (J p U : ℕ) : ℕ := p^(J+1)*(U+1)

def Inv (μ : ℕ → ℤ) (J L p occ maps dst0 dst1 work : ℕ)
    (sel : ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (s a b r0 r1 : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [J,L,p,occ,maps,dst0,dst1,work,j,s,a,b,r0,r1],ν⟩ ∧
    Rows ν dst0 dst1 L p sel w0 w1 j ∧ Kept μ ν dst0 ∧ Powers ν work J p

theorem row_end_le {J L j : ℕ} (hj : j < J) : j*L+L ≤ J*L := by
  calc
    j*L+L = (j+1)*L := by ring
    _ ≤ J*L := Nat.mul_le_mul_right L (by omega)

theorem map_end_le {M L s : ℕ} (hs : s < M) : 2*L*s+L+L ≤ 2*L*M := by
  calc
    2*L*s+L+L = 2*L*(s+1) := by ring
    _ ≤ 2*L*M := Nat.mul_le_mul_left (2*L) (by omega)

theorem meets {pMain pPowers pScale : ℕ}
    (hmain : P[pMain]? = some (body pPowers pScale))
    (hpowers : P[pPowers]? = some powTableBody)
    (hscale : P[pScale]? = some LightScaleArray.body)
    {μ : ℕ → ℤ} {J L p occ maps dst0 dst1 work U M d : ℕ}
    (sel : ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p)
    (hocc : occ+J ≤ dst0) (hmaps : maps+2*L*M ≤ dst0)
    (hdst0 : dst0+J*L ≤ dst1) (hdst1 : dst1+J*L ≤ work)
    (hspace : work+(J+1) ≤ lim.space)
    (hword : (word J p U : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsel : ∀ j < J, sel j < M)
    (hselRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hread0 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+i) = (w0 s i : ℤ))
    (hread1 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+L+i) = (w1 s i : ℤ))
    (hbound0 : ∀ s < M, ∀ i < L, w0 s i ≤ U)
    (hbound1 : ∀ s < M, ∀ i < L, w1 s i ≤ U) :
    Meets lim P pMain d [J,L,p,occ,maps,dst0,dst1,work] μ (time J L)
      (fun _ ν => Rows ν dst0 dst1 L p sel w0 w1 J ∧
        Kept μ ν dst0 ∧ Powers ν work J p) := by
  have hpw : ∀ i ≤ J+1, ((p^i : ℕ) : ℤ) ≤ lim.word := by
    intro i hi
    have hh : p^i ≤ word J p U :=
      (Nat.pow_le_pow_right hp hi).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (by exact_mod_cast hh : ((p^i : ℕ) : ℤ) ≤ (word J p U : ℤ)).trans hword
  have hpb : (p : ℤ) ≤ lim.word := by simpa using hpw 1 (by omega)
  apply Meets.of_body hmain
  unfold body time
  have hpCall := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := J+1) (b := p) hpowers hw hspace hpw
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, roundTime, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, roundTime, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, roundTime, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro rPow ν₀ ⟨hpow,hkeep₀⟩; try with_unfolding_none refine Ends.skip ?_))
  refine Ends.for (Inv μ J L p occ maps dst0 dst1 work sel w0 w1)
    J (roundTime L) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,0,0,ν₀,?_,?_,?_,?_⟩
    · simp [update_frame_setLocal]
      change frame [(J : ℤ),L,p,occ,maps,dst0,dst1,work,0] =
        frame ([(J : ℤ),L,p,occ,maps,dst0,dst1,work,0] ++ [0,0,0,0,0])
      exact (frame_append_zeros _ 5).symm
    · intro a ha
      omega
    · intro a ha
      exact hkeep₀ a (Or.inl (by omega))
    · intro i hi
      have hh := hpow i (by simp; omega)
      simpa only [getElem_powList] using hh
  case round =>
    rintro j _ hj _ ⟨s,a,b,r0,r1,ν,rfl,hrows,hkept,hpows⟩
    have hs := hsel j hj
    have hme := map_end_le (L := L) hs
    have hre := row_end_le (L := L) hj
    have htwo : 2*L ≤ lim.space :=
      (Nat.le_mul_of_pos_right (2*L) (by omega : 0 < M)).trans (by omega)
    have hprod : 2*(L : ℤ)*(sel j : ℤ) ≤ lim.word := by
      have hh : 2*L*sel j ≤ lim.space := by omega
      exact (by exact_mod_cast hh : 2*(L : ℤ)*(sel j : ℤ) ≤ lim.space).trans hw
    have hprodNonneg : 0 ≤ 2*(L : ℤ)*(sel j : ℤ) := by positivity
    have haddrWord : (maps : ℤ)+2*(L : ℤ)*(sel j : ℤ) ≤ lim.word := by
      have hh : maps+2*L*sel j ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (maps : ℤ)+2*(L : ℤ)*(sel j : ℤ) ≤ lim.space).trans hw
    have haddrEndWord : (maps : ℤ)+2*(L : ℤ)*(sel j : ℤ)+(L : ℤ)+(L : ℤ) ≤ lim.word := by
      have hh : maps+2*L*sel j+L+L ≤ lim.space := by omega
      exact (by exact_mod_cast hh :
        (maps : ℤ)+2*(L : ℤ)*(sel j : ℤ)+(L : ℤ)+(L : ℤ) ≤ lim.space).trans hw
    have hrowProd : (j : ℤ)*(L : ℤ) ≤ lim.word := by
      have hh : j*L ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (j : ℤ)*(L : ℤ) ≤ lim.space).trans hw
    have hrowNonneg : 0 ≤ (j : ℤ)*(L : ℤ) := by positivity
    have hselection : ν (occ+j) = (sel j : ℤ) :=
      (hkept _ (by omega)).trans (hselRead j hj)
    have hpower := hpows j (by omega)
    have hread0' : ∀ i < L, ν (maps+2*L*sel j+i) = (w0 (sel j) i : ℤ) := by
      intro i hi
      exact (hkept _ (by omega)).trans (hread0 _ hs i hi)
    have hread1' : ∀ i < L, ν (maps+2*L*sel j+L+i) = (w1 (sel j) i : ℤ) := by
      intro i hi
      exact (hkept _ (by omega)).trans (hread1 _ hs i hi)
    have hv0 : ∀ i < L, |(p^j : ℕ)*ν (maps+2*L*sel j+i)| ≤ lim.word := by
      intro i hi
      rw [hread0' i hi]
      have hh : p^j*w0 (sel j) i ≤ word J p U :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega))
          ((hbound0 _ hs i hi).trans (Nat.le_succ U))
      have hz : (((p^j*w0 (sel j) i : ℕ) : ℤ)) ≤ lim.word :=
        (by exact_mod_cast hh : ((p^j*w0 (sel j) i : ℕ) : ℤ) ≤ (word J p U : ℤ)).trans hword
      simpa only [Nat.cast_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Int.abs_natCast] using hz
    unfold roundBody roundTime
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (maps+2*L*sel j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hselection, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hselection, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hselection, LightScaleArray.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst0+j*L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightScaleArray.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (dst1+j*L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightScaleArray.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hcall0 := LightScaleArray.meets (d := d+1) (src := maps+2*L*sel j)
      (dst := dst0+j*L) (n := L) (c := (p^j : ℕ)) hscale hw (by omega) (by omega)
      (Or.inr (Or.inl (by omega))) hv0
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall0 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall0 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpower, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpower, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpower, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro q0 ν₁ ⟨hout0,hkeep0⟩; try with_unfolding_none refine Ends.skip ?_))
    have hpower₁ : ν₁ (work+j) = ((p^j : ℕ) : ℤ) :=
      (hkeep0 _ (Or.inr (by omega))).trans hpower
    have hread1'' : ∀ i < L, ν₁ (maps+2*L*sel j+L+i) = (w1 (sel j) i : ℤ) := by
      intro i hi
      exact (hkeep0 _ (Or.inl (by omega))).trans (hread1' i hi)
    have hv1 : ∀ i < L, |(p^j : ℕ)*ν₁ (maps+2*L*sel j+L+i)| ≤ lim.word := by
      intro i hi
      rw [hread1'' i hi]
      have hh : p^j*w1 (sel j) i ≤ word J p U :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega))
          ((hbound1 _ hs i hi).trans (Nat.le_succ U))
      have hz : (((p^j*w1 (sel j) i : ℕ) : ℤ)) ≤ lim.word :=
        (by exact_mod_cast hh : ((p^j*w1 (sel j) i : ℕ) : ℤ) ≤ (word J p U : ℤ)).trans hword
      simpa only [Nat.cast_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Int.abs_natCast] using hz
    have hcall1 := LightScaleArray.meets (d := d+1) (src := maps+2*L*sel j+L)
      (dst := dst1+j*L) (n := L) (c := (p^j : ℕ)) hscale hw (by omega) (by omega)
      (Or.inr (Or.inl (by omega))) hv1
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall1 _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall1 ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpower₁, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpower₁, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpower₁, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro q1 ν₂ ⟨hout1,hkeep1⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,((maps+2*L*sel j : ℕ) : ℤ),((dst0+j*L : ℕ) : ℤ),
      ((dst1+j*L : ℕ) : ℤ),q0,q1,ν₂,?_,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro a ha i hi
      by_cases haj : a = j
      · subst a
        constructor
        · rw [hkeep1 _ (Or.inl (by omega)),hout0 i hi,hread0' i hi,Nat.cast_mul]
        · simpa only [Nat.cast_mul] using (hout1 i hi).trans (by rw [hread1'' i hi])
      · have hal : a < j := by omega
        have he : a*L+i < j*L := by
          have hh := row_end_le (L := L) hal
          omega
        constructor
        · exact (hkeep1 _ (Or.inl (by omega))).trans
            ((hkeep0 _ (Or.inl (by omega))).trans (hrows a hal i hi).1)
        · exact (hkeep1 _ (Or.inl (by omega))).trans
            ((hkeep0 _ (Or.inr (by omega))).trans (hrows a hal i hi).2)
    · intro a ha
      exact (hkeep1 _ (Or.inl (by omega))).trans
        ((hkeep0 _ (Or.inl (by omega))).trans (hkept a ha))
    · intro a ha
      exact (hkeep1 _ (Or.inr (by omega))).trans
        ((hkeep0 _ (Or.inr (by omega))).trans (hpows a ha))
  case done =>
    rintro _ _ ⟨s,a,b,r0,r1,ν,rfl,hrows,hkept,hpows⟩
    exact ⟨hrows,hkept,hpows⟩
  case bound =>
    rintro j _ hj _ ⟨s,a,b,r0,r1,ν,rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1 2,powTableBody,LightScaleArray.body]

theorem program_meets {μ : ℕ → ℤ} {J L p occ maps dst0 dst1 work U M d : ℕ}
    (sel : ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p)
    (hocc : occ+J ≤ dst0) (hmaps : maps+2*L*M ≤ dst0)
    (hdst0 : dst0+J*L ≤ dst1) (hdst1 : dst1+J*L ≤ work)
    (hspace : work+(J+1) ≤ lim.space)
    (hword : (word J p U : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsel : ∀ j < J, sel j < M)
    (hselRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hread0 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+i) = (w0 s i : ℤ))
    (hread1 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+L+i) = (w1 s i : ℤ))
    (hbound0 : ∀ s < M, ∀ i < L, w0 s i ≤ U)
    (hbound1 : ∀ s < M, ∀ i < L, w1 s i ≤ U) :
    Meets lim program 0 d [J,L,p,occ,maps,dst0,dst1,work] μ (time J L)
      (fun _ ν => Rows ν dst0 dst1 L p sel w0 w1 J ∧
        Kept μ ν dst0 ∧ Powers ν work J p) :=
  meets rfl rfl rfl sel w0 w1 hw hp hocc hmaps hdst0 hdst1 hspace hword hd
    hsel hselRead hread0 hread1 hbound0 hbound1

theorem time_bound (J L : ℕ) : time J L ≤ 300*(J+1)*(L+1) := by
  unfold time roundTime LightScaleArray.time powTableTime
  nlinarith

end ThreeSum.LightBlockCoefficients
end

section
/-! unit: Submission.ThreeSum.BlockCoefficientRows (from Submission/Submission/ThreeSum/BlockCoefficientRows.lean) -/

/-!
# Reading constructed block coefficients in the flat mask order

The imperative coefficient constructor writes rows. The mask evaluator reads
one flat array. These lemmas identify the two layouts, including empty ground
sets, and specialize them to the unchanged schedule-occurrence encoding.
-/

namespace ThreeSum.BlockCoefficientRows

open BlockRows BlockIndex BlockEncoding GlobalEncoding LocalCoverBounds

def flat (J L p : ℕ) (sel : ℕ → ℕ) (w : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  OneHotMask.extend fun i : Fin (J*L) =>
    let c := (coordEquiv J L).symm i
    p^c.1.val * w (sel c.1.val) c.2.val

theorem rows_flat {μ : ℕ → ℤ} {dst0 dst1 J L p : ℕ}
    {sel : ℕ → ℕ} {w0 w1 : ℕ → ℕ → ℕ}
    (hrows : LightBlockCoefficients.Rows μ dst0 dst1 L p sel w0 w1 J) :
    (∀ i < J*L, μ (dst0+i) = (flat J L p sel w0 i : ℤ)) ∧
    (∀ i < J*L, μ (dst1+i) = (flat J L p sel w1 i : ℤ)) := by
  have read (dst : ℕ) (w : ℕ → ℕ → ℕ)
      (hr : ∀ a < J, ∀ x < L, μ (dst+a*L+x) = (p^a*w (sel a) x : ℤ)) :
      ∀ i < J*L, μ (dst+i) = (flat J L p sel w i : ℤ) := by
    intro i hi
    let c := (coordEquiv J L).symm ⟨i,hi⟩
    have hc : c.1.val*L+c.2.val = i := by
      rw [← coordEquiv_val]
      exact congrArg Fin.val ((coordEquiv J L).apply_symm_apply ⟨i,hi⟩)
    have hf : flat J L p sel w i = p^c.1.val*w (sel c.1.val) c.2.val := by
      simp only [flat,OneHotMask.extend,hi,dite_true]
      rfl
    rw [hf]
    simpa only [Nat.add_assoc,hc,Nat.cast_mul,Nat.cast_pow] using
      hr c.1.val c.1.isLt c.2.val c.2.isLt
  exact ⟨read dst0 w0 (fun a ha x hx => (hrows a ha x hx).1),
    read dst1 w1 (fun a ha x hx => (hrows a ha x hx).2)⟩

theorem flat_le {J L p U M : ℕ} {sel : ℕ → ℕ} {w : ℕ → ℕ → ℕ}
    (hp : 1 ≤ p) (hsel : ∀ j < J, sel j < M)
    (hbound : ∀ s < M, ∀ i < L, w s i ≤ U) {i : ℕ} (hi : i < J*L) :
    flat J L p sel w i ≤ p^J*U := by
  let c := (coordEquiv J L).symm ⟨i,hi⟩
  change (if h : i < J*L then _ else 0) ≤ _
  rw [dif_pos hi]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (Nat.le_of_lt c.1.isLt))
    (hbound _ (hsel _ c.1.isLt) _ c.2.isLt)

def occurrenceIndices {h J : ℕ} (o : Occurrences h J) : ℕ → ℕ :=
  OneHotMask.extend fun i => (o i).val

@[simp] theorem occurrenceIndices_fin {h J : ℕ} (o : Occurrences h J) (i : Fin J) :
    occurrenceIndices o i.val = (o i).val := by
  exact OneHotMask.extend_fin _ i

def mapRow (h : ℕ) (b : Bool) (s : ℕ) : ℕ → ℕ :=
  if hs : s < scheduleSize h then
    OneHotMask.extend fun i : Fin (512*h) => (mapAt h ⟨s,hs⟩ (i,b)).val
  else fun _ => 0

@[simp] theorem mapRow_fin {h : ℕ} (b : Bool) (s : Occurrence h) (i : Fin (512*h)) :
    mapRow h b s.val i.val = (mapAt h s (i,b)).val := by
  simp only [mapRow,s.isLt,dite_true,OneHotMask.extend_fin]

theorem occurrenceIndices_lt {h J : ℕ} (o : Occurrences h J) {j : ℕ} (hj : j < J) :
    occurrenceIndices o j < scheduleSize h := by
  exact (occurrenceIndices_fin o ⟨j,hj⟩).trans_lt (o ⟨j,hj⟩).isLt

theorem mapRow_le {h : ℕ} (b : Bool) {s i : ℕ}
    (hs : s < scheduleSize h) (hi : i < 512*h) : mapRow h b s i ≤ localPrime h := by
  rw [mapRow_fin b ⟨s,hs⟩ ⟨i,hi⟩]
  exact Nat.le_of_lt (ZMod.val_lt _)

theorem flat_coefficient {h J : ℕ} (o : Occurrences h J) (b : Bool) :
    flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h b) =
      OneHotMask.extend (coefficient o b ∘ (coordEquiv J (512*h)).symm) := by
  unfold flat
  apply congrArg OneHotMask.extend
  funext i
  simp only [occurrenceIndices_fin,mapRow_fin,Function.comp_apply,coefficient]

theorem eval_left {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) :
    (OneHotMask.eval
      (flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h false))
      (flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h true))
      (J*(512*h)) (SubsetAddress.subsetMask (indexSet S)) : ℤ) = endpointLeft o S := by
  rw [flat_coefficient,flat_coefficient]
  exact maskHash_left o S

theorem eval_right {h J : ℕ} (o : Occurrences h J)
    (S : Finset (Coord J (512*h))) :
    (OneHotMask.eval
      (flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h true))
      (flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h false))
      (J*(512*h)) (SubsetAddress.subsetMask (indexSet S)) : ℤ) = endpointRight o S := by
  rw [flat_coefficient,flat_coefficient]
  exact maskHash_right o S

end ThreeSum.BlockCoefficientRows
end

section
/-! unit: Submission.ThreeSum.OutputKeyMasks (from Submission/Submission/ThreeSum/OutputKeyMasks.lean) -/

/-!
# Local output keys from ordinary stored masks and coefficient rows

This identifies the two nonnegative masked sums used by the imperative
local-key program with the unchanged signed `GlobalEncoding.rawOutput`.
-/

namespace ThreeSum.OutputKeyMasks

open GlobalEncoding LocalHashMoments LocalCoverBounds
open OneHotMask SubsetAddress
open scoped BigOperators

theorem extend_zero (L : ℕ) : extend (fun _ : Fin L => 0)=(fun _ : ℕ => 0) := by
  funext i
  simp [extend]

theorem eval_outside {L : ℕ} (Q : Finset (Fin L)) (w : Fin L → ℕ) :
    (eval (extend w) (fun _ => 0) L (subsetMask Q) : ℤ) =
      ∑ i : Fin L, if i ∈ Q then (0 : ℤ) else (w i : ℤ) := by
  rw [← extend_zero L,eval_subsetMask]
  push_cast
  rfl

theorem eval_difference {h L : ℕ} (w : Weight L (LocalField h))
    (Q : Finset (Fin L)) :
    (eval (extend fun i => (w (i,true)).val) (fun _ => 0) L (subsetMask Q) : ℤ)-
      (eval (extend fun i => (w (i,false)).val) (fun _ => 0) L (subsetMask Q) : ℤ)
      = rawOutput w Q := by
  rw [eval_outside,eval_outside,← Finset.sum_sub_distrib]
  unfold rawOutput
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ Q <;> simp [hi]

theorem mapRow_eq {h : ℕ} (b : Bool) (o : Occurrence h) :
    BlockCoefficientRows.mapRow h b o.val =
      extend (fun i : Fin (512*h) => (mapAt h o (i,b)).val) := by
  simp only [BlockCoefficientRows.mapRow,o.isLt,dite_true]

theorem indexed_blockKey {h : ℕ} (o : Occurrence h)
    (i : Fin ((512*h).choose (2*h))) :
    (eval (BlockCoefficientRows.mapRow h true o.val) (fun _ => 0) (512*h)
      (LocalMaskGraph.maskAt (512*h) (2*h) i.val) : ℤ)-
      (eval (BlockCoefficientRows.mapRow h false o.val) (fun _ => 0) (512*h)
      (LocalMaskGraph.maskAt (512*h) (2*h) i.val) : ℤ) =
      blockKey (o,GlobalKeyEnumeration.layerRecord h i) := by
  rw [mapRow_eq,mapRow_eq,← LocalMaskGraph.subsetMask_setAt i.isLt,eval_difference]
  rfl

end ThreeSum.OutputKeyMasks
end

section
/-! unit: Submission.ThreeSum.LightOneHot (from Submission/Submission/ThreeSum/LightOneHot.lean) -/

/-!
# A fixed word-RAM one-hot hash evaluator

The recursive procedure visits the mask's bit positions in decreasing order,
reads the selected coefficient, and adds it. Its time is linear in the width,
independent of the mask's numeric magnitude. The public wrapper constructs
its own powers-of-two table and preserves both coefficient arrays.
-/

namespace ThreeSum.LightOneHot

open Light ThreeSum.OneHotMask ThreeSum.LightSubsetAddress

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {lim : Limits} {P : Program}

/-- Arguments are current width, mask, original width, power table, and the
two coefficient arrays. Local 6 retains the current coordinate. -/
def body (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 0)))
    ((Stmt.seq (.set 6 ((Expr.op Op.sub (v 0 ) ( k 1))) ) (
      .ite ((Cond.lt (v 1 ) ( M ((Expr.op Op.add (v 3 ) ( v 6))))))
        ((Stmt.seq (.call pSelf [v 6,v 1,v 2,v 3,v 4,v 5] 0 ) (
          .set 0 ((Expr.op Op.add (v 0 ) ( M ((Expr.op Op.add (v 4 ) ( v 6)))))))))
        ((Stmt.seq (.call pSelf [v 6,(Expr.op Op.sub (v 1 ) ( M ((Expr.op Op.add (v 3 ) ( v 6))))),v 2,v 3,v 4,v 5] 0 ) (
          .set 0 ((Expr.op Op.add (v 0 ) ( M ((Expr.op Op.add (v 5 ) ( v 6))))))))))))
    (.set 0 (k 0))

def time (L : ℕ) : ℕ := 100*L+30

def word (W U : ℕ) : ℕ := 2^(W+1)+(W+1)*U

theorem meets {pHash W powers src0 src1 U : ℕ}
    (hprog : P[pHash]? = some (body pHash))
    (μ : ℕ → ℤ) (w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hsrc0 : src0+W ≤ lim.space) (hsrc1 : src1+W ≤ lim.space)
    (hword : (word W U : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W)
    (hread0 : ∀ i < W, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < W, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < W, w0 i ≤ U) (hbound1 : ∀ i < W, w1 i ≤ U) :
    ∀ L m : ℕ, L ≤ W → m < 2^L →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pHash d [L,m,W,powers,src0,src1] μ (time L)
        (fun r μ' => r = (OneHotMask.eval w0 w1 L m : ℤ) ∧ μ' = μ) := by
  have hpBound : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(W+1) ≤ word W U := by unfold word; omega
    exact (by exact_mod_cast hh : ((2^(W+1) : ℕ) : ℤ) ≤ (word W U : ℤ)).trans hword
  have hvBound : ((W*U : ℕ) : ℤ) ≤ lim.word := by
    have hh : W*U ≤ word W U := by
      calc
        W*U ≤ (W+1)*U := Nat.mul_le_mul_right U (Nat.le_succ W)
        _ ≤ 2^(W+1)+(W+1)*U := Nat.le_add_left _ _
    exact (by exact_mod_cast hh : ((W*U : ℕ) : ℤ) ≤ (word W U : ℤ)).trans hword
  intro L
  induction L with
  | zero =>
    intro m hL hm d hd
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩
  | succ L ih =>
    intro m hL hm d hd
    have hLW : L ≤ W := by omega
    have hLt : L < W := by omega
    have hpm := hpowers L hLW
    have h0 := hread0 L hLt
    have h1 := hread1 L hLt
    have h0U := hbound0 L hLt
    have h1U := hbound1 L hLt
    have h0Nonneg : (0 : ℤ) ≤ w0 L := Int.natCast_nonneg _
    have h1Nonneg : (0 : ℤ) ≤ w1 L := Int.natCast_nonneg _
    have hpLe : (2^L : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpZ : ((2^L : ℕ) : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast hpLe : ((2^L : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hpBound
    have hmLe : m < 2^(W+1) := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmZ : (m : ℤ) < ((2^(W+1) : ℕ) : ℤ) := by exact_mod_cast hmLe
    have hpNonneg : (0 : ℤ) ≤ μ (powers+L) := by rw [hpm]; exact Int.natCast_nonneg _
    have h0' : ∀ i < L, w0 i ≤ U := fun i hi => hbound0 i (by omega)
    have h1' : ∀ i < L, w1 i ≤ U := fun i hi => hbound1 i (by omega)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hpm hpZ hmZ hpBound
    apply Meets.of_body hprog
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((m : ℤ) < μ (powers+L)) (fun hloZ => ?_) (fun hhiZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hlo : m < 2^L := by rw [hpm] at hloZ; exact_mod_cast hloZ
      have hchild := ih m hLW hlo (d+1) (by omega)
      have he := OneHotMask.eval_le (m := m) h0' h1'
      have hs : OneHotMask.eval w0 w1 L m + w0 L ≤ W*U := by nlinarith
      have hsZ : (OneHotMask.eval w0 w1 L m : ℤ)+(w0 L : ℤ) ≤ ((W*U : ℕ) : ℤ) := by
        exact_mod_cast hs
      have heNonneg : (0 : ℤ) ≤ OneHotMask.eval w0 w1 L m := Int.natCast_nonneg _
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (OneHotMask.eval w0 w1 L m+w0 L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, h0, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, h0, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, h0, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [OneHotMask.eval,hlo],rfl⟩
    · have hhi : ¬m < 2^L := by
        intro hh
        apply hhiZ
        rw [hpm]
        exact_mod_cast hh
      have hpM : 2^L ≤ m := Nat.le_of_not_gt hhi
      have hrest : m-2^L < 2^L := by rw [pow_succ] at hm; omega
      have hsub : (m : ℤ)-((2^L : ℕ) : ℤ) = ((m-2^L : ℕ) : ℤ) := by omega
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hsub
      have hchild := ih (m-2^L) hLW hrest (d+1) (by omega)
      have he := OneHotMask.eval_le (m := m-2^L) h0' h1'
      have hs : OneHotMask.eval w0 w1 L (m-2^L)+w1 L ≤ W*U := by nlinarith
      have hsZ : (OneHotMask.eval w0 w1 L (m-2^L) : ℤ)+(w1 L : ℤ) ≤ ((W*U : ℕ) : ℤ) := by
        exact_mod_cast hs
      have heNonneg : (0 : ℤ) ≤ OneHotMask.eval w0 w1 L (m-2^L) := Int.natCast_nonneg _
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpm, hsub, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hpm, hsub, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hpm, hsub, time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (OneHotMask.eval w0 w1 L (m-2^L)+w1 L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, h1, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, h1, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, h1, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [OneHotMask.eval,hhi],rfl⟩

def setupBody (pPowers pHash : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 4,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 5 ) (
  .call pHash [v 0,v 1,v 0,v 4,v 2,v 3] 0
))

def setupTime (L : ℕ) : ℕ := powTableTime (L+1)+time L+40

theorem setup_meets {pMain pPowers pHash : ℕ}
    (hmain : P[pMain]? = some (setupBody pPowers pHash))
    (hpowers : P[pPowers]? = some powTableBody)
    (hhash : P[pHash]? = some (body pHash))
    {μ : ℕ → ℤ} {L m src0 src1 work U d : ℕ} (w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hsrc0 : src0+L ≤ work) (hsrc1 : src1+L ≤ work)
    (hword : (word L U : ℤ) ≤ lim.word)
    (hm : m < 2^L) (hd : d+L+1 ≤ lim.depth)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim P pMain d [L,m,src0,src1,work] μ (setupTime L)
      (fun r μ' => r = (OneHotMask.eval w0 w1 L m : ℤ) ∧
        Powers μ' work L ∧ SameOutside μ μ' work (L+1)) := by
  have hpBound : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(L+1) ≤ word L U := by unfold word; omega
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤ (word L U : ℤ)).trans hword
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hh
    exact hz.trans hpBound
  apply Meets.of_body hmain
  unfold setupBody setupTime
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := L+1) (b := 2) hpowers hw hspace (by
      intro j hj
      have hh : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      exact (by exact_mod_cast hh : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hpBound)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpow ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, time] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcall := meets (W := L) (powers := work) (src0 := src0) (src1 := src1) (U := U)
    hhash μ₁ w0 w1 hw hspace (by omega) (by omega) hword
    (powers_of_segment hpowSeg)
    (by intro i hi; rw [hsame (src0+i) (Or.inl (by omega))]; exact hread0 i hi)
    (by intro i hi; rw [hsame (src1+i) (Or.inl (by omega))]; exact hread1 i hi)
    hbound0 hbound1 L m le_rfl hm (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, time] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  exact ⟨by simpa using hres,powers_of_segment hpowSeg,hsame⟩

def program : Program := [setupBody 1 2,powTableBody,body 2]

theorem program_meets {μ : ℕ → ℤ} {L m src0 src1 work U d : ℕ} (w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hsrc0 : src0+L ≤ work) (hsrc1 : src1+L ≤ work)
    (hword : (word L U : ℤ) ≤ lim.word)
    (hm : m < 2^L) (hd : d+L+1 ≤ lim.depth)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim program 0 d [L,m,src0,src1,work] μ (setupTime L)
      (fun r μ' => r = (OneHotMask.eval w0 w1 L m : ℤ) ∧
        Powers μ' work L ∧ SameOutside μ μ' work (L+1)) :=
  setup_meets rfl rfl rfl w0 w1 hw hspace hsrc0 hsrc1 hword hm hd
    hread0 hread1 hbound0 hbound1

theorem setupTime_bound (L : ℕ) : setupTime L ≤ 200*(L+1) := by
  unfold setupTime powTableTime time
  omega

end ThreeSum.LightOneHot
end

section
/-! unit: Submission.ThreeSum.LightMaskHashes (from Submission/Submission/ThreeSum/LightMaskHashes.lean) -/

/-!
# Evaluating a whole list of one-hot mask hashes

This wrapper builds the powers table itself, hashes each stored mask, and
writes the raw nonnegative values. It is shared by the local-cover matrix
construction and input-source encoding. The cost is linear in the number
of masks times their width; no evaluation oracle is assumed.
-/

namespace ThreeSum.LightMaskHashes

open Light LightSubsetAddress

set_option maxHeartbeats 1000000

def loopBody (pHash : ℕ) : Stmt :=
  .for 7 (v 3) (
    (Stmt.seq (
    .call pHash [v 0,M ((Expr.op Op.add (v 1 ) ( v 7))),v 0,v 6,v 4,v 5] 8 ) (
    .store ((Expr.op Op.add (v 2 ) ( v 7))) (v 8))))

def body (pPowers pHash : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 6,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 8 ) (
  loopBody pHash
))

def time (L n : ℕ) : ℕ := powTableTime (L+1)+n*(LightOneHot.time L+70)+50

def Inv (μ : ℕ → ℤ) (mask w0 w1 : ℕ → ℕ)
    (L masks dst n src0 src1 work i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,masks,dst,n,src0,src1,work,i,r],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (OneHotMask.eval w0 w1 L (mask j) : ℤ)) ∧
    Powers μ' work L ∧ KeptBut μ μ' work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pPowers pHash : ℕ}
    (hmain : P[pMain]? = some (body pPowers pHash))
    (hpowers : P[pPowers]? = some powTableBody)
    (hhash : P[pHash]? = some (LightOneHot.body pHash))
    {μ : ℕ → ℤ} {L masks dst n src0 src1 work U : ℕ}
    (mask w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+1 ≤ lim.depth)
    (hspace : work+(L+1) ≤ lim.space)
    (hmasks : masks+n ≤ dst) (hsrc0 : src0+L ≤ dst) (hsrc1 : src1+L ≤ dst)
    (hdst : dst+n ≤ work)
    (hword : (LightOneHot.word L U : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim P pMain d [L,masks,dst,n,src0,src1,work] μ (time L n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = (OneHotMask.eval w0 w1 L (mask i) : ℤ)) ∧
        Powers μ' work L ∧ KeptBut μ μ' work dst n) := by
  have hpWord : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(L+1) ≤ LightOneHot.word L U := by unfold LightOneHot.word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have htwo : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hpWord
  have hvalWord : ((L*U : ℕ) : ℤ) ≤ lim.word := by
    have hh : L*U ≤ LightOneHot.word L U := by
      unfold LightOneHot.word
      exact (Nat.mul_le_mul_right U (Nat.le_succ L)).trans (Nat.le_add_left _ _)
    exact (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work) (L := L+1) (b := 2)
    hpowers hw hspace (by
      intro j hj
      exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))).trans hpWord)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOneHot.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightOneHot.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightOneHot.time] <;> omega)
      on_goal -1 => (rintro r μ₁ ⟨hpow,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpow' : Powers μ₁ work L := powers_of_segment hpow
  unfold loopBody
  refine Ends.for (Inv μ mask w0 w1 L masks dst n src0 src1 work) n (LightOneHot.time L+62)
    ?_ ?_ ?_ ?_
  · refine ⟨r,μ₁,?_,?_,hpow',?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      omega
    · intro a ⟨ha,hout⟩
      exact hkept a (Or.inl ha)
  · rintro i _ hi _ ⟨r,μ',rfl,written,pows,kept⟩
    have hmr : μ' (masks+i) = (mask i : ℤ) :=
      (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hmaskRead i hi)
    have h0 : ∀ j < L, μ' (src0+j) = (w0 j : ℤ) := by
      intro j hj
      exact (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hread0 j hj)
    have h1 : ∀ j < L, μ' (src1+j) = (w1 j : ℤ) := by
      intro j hj
      exact (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hread1 j hj)
    have he := OneHotMask.eval_le (m := mask i) hbound0 hbound1
    have heWord : (OneHotMask.eval w0 w1 L (mask i) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr he).trans hvalWord
    have hh := LightOneHot.meets (W := L) (powers := work) (src0 := src0) (src1 := src1)
      (U := U) hhash μ' w0 w1 hw hspace (by omega) (by omega) hword pows h0 h1 hbound0 hbound1
      L (mask i) le_rfl (hmaskLt i hi) (d+1) (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmr, LightOneHot.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmr, LightOneHot.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmr, LightOneHot.time] <;> omega)
      on_goal -1 => (rintro v μ₂ ⟨hv,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (OneHotMask.eval w0 w1 L (mask i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, LightOneHot.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, LightOneHot.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, LightOneHot.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,v,Function.update μ' (dst+i) (OneHotMask.eval w0 w1 L (mask i) : ℤ),
      by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact written j hj
      · simp
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact pows j hj
    · intro a ⟨ha,hout⟩
      rw [Function.update_of_ne (by omega)]
      exact kept a ⟨ha,hout⟩
  · rintro _ _ ⟨r,μ',rfl,written,pows,kept⟩
    exact ⟨written,pows,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_,_⟩
    simp

def program : Program := [body 1 2,powTableBody,LightOneHot.body 2]

theorem program_meets
    {μ : ℕ → ℤ} {L masks dst n src0 src1 work U : ℕ}
    (mask w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+1 ≤ lim.depth)
    (hspace : work+(L+1) ≤ lim.space)
    (hmasks : masks+n ≤ dst) (hsrc0 : src0+L ≤ dst) (hsrc1 : src1+L ≤ dst)
    (hdst : dst+n ≤ work)
    (hword : (LightOneHot.word L U : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L)
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim program 0 d [L,masks,dst,n,src0,src1,work] μ (time L n)
      (fun _ μ' => (∀ i < n, μ' (dst+i) = (OneHotMask.eval w0 w1 L (mask i) : ℤ)) ∧
        Powers μ' work L ∧ KeptBut μ μ' work dst n) :=
  meets rfl rfl rfl mask w0 w1 hw hd hspace hmasks hsrc0 hsrc1 hdst hword
    hmaskRead hmaskLt hread0 hread1 hbound0 hbound1

theorem time_bound (L n : ℕ) : time L n ≤ 300*(L+1)*(n+1) := by
  unfold time powTableTime LightOneHot.time
  nlinarith

end ThreeSum.LightMaskHashes
end


