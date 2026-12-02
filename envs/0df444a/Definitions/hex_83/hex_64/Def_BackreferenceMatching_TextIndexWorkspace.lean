-- Prove2me | Definitions.hex_83.hex_64.Def_BackreferenceMatching_TextIndexWorkspace
-- name    : BackreferenceMatching_TextIndexWorkspace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-02T06:19:58.321564+00:00
-- url     : https://prove2.me/theorems/83649d96-21ac-5e1a-85bb-ae3214c33010
-- title:
--   A text workspace for suffix and repetition queries
-- statement:
--   The input alphabet consists of the integers below a fixed bound. The text workspace keeps the original word and its reversal, suffix ranks and range minima, and information about primitive periodic intervals. Its predicates say exactly which entries of the machine's arrays represent these objects. The command and its cost specify how preprocessing populates the workspace.
-- source:
--   S. Kumabe and Y. Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289. https://arxiv.org/abs/2605.07289

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages
import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Count
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace BackreferenceMatching.RangeProduct
end BackreferenceMatching.RangeProduct
namespace BackreferenceMatching.Repetition.IndexRAM
end BackreferenceMatching.Repetition.IndexRAM

-- BackreferenceMatching.ArrayIteration
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def next (i : String) := Com.assign i (.add (.var i) (.lit 1))
def up (i limit : String) (body : Com) : Com := .while (.lt (.var i) (.var limit)) (.seq body (next i))
def forRange (i limit : String) (body : Com) : Com := .seq (.assign i (.lit 0)) (up i limit body)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.DyadicSubstrings
section
namespace BackreferenceMatching.SubstringIndex
variable {α : Type} [DecidableEq α]
def slice (text : List α) (i n : ℕ) := (text.drop i).take n
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.DyadicLCE
section
namespace BackreferenceMatching.SubstringIndex
variable {α : Type}
def Common (text : List α) (i j m : ℕ) := i+m≤ text.length ∧ j+m≤ text.length ∧ slice text i m=slice text j m
theorem Common.shorten {w : List α} {i j m l : ℕ} (h : Common w i j m) (lt : l≤ m) : Common w i j l := by
  obtain ⟨a,b,eq⟩ := h
  exact ⟨by omega,by omega,by simpa [slice,List.take_take,Nat.min_eq_left lt] using congrArg (List.take l) eq⟩
theorem common_add (w : List α) (i j m t : ℕ) :
    Common w i j (m+t) ↔ Common w i j m ∧ Common w (i+m) (j+m) t := by
  have tail (x : ℕ) : (slice w x (m+t)).drop m=slice w (x+m) t := by
    simp [slice,List.drop_take,List.drop_drop,Nat.add_comm]
  have parts (x : ℕ) : slice w x (m+t)=slice w x m++slice w (x+m) t := by
    simp [slice,List.take_add,List.drop_drop,Nat.add_comm]
  constructor
  · intro h
    obtain ⟨a,b,eq⟩ := h
    exact ⟨Common.shorten ⟨a,b,eq⟩ (by omega),by omega,by omega,
      (tail i).symm.trans ((congrArg (List.drop m) eq).trans (tail j))⟩
  · rintro ⟨⟨_,_,f⟩,a,b,t⟩
    exact ⟨by omega,by omega,by rw [parts,parts,f,t]⟩
/-- A level visits exactly one dyadic block and makes one recursive call. -/
def extend (equalAt : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,i,j =>
    let d := 2^k
    if equalAt k i j then d+extend equalAt k (i+d) (j+d) else extend equalAt k i j
theorem extend_correct (w : List α) (query : ℕ → ℕ → ℕ → Bool)
    (correct : ∀ k i j, query k i j=true ↔ Common w i j (2^k))
    (k i j : ℕ) (hi : i≤ w.length) (hj : j≤ w.length) :
    let l := extend query k i j
    l< 2^k ∧ Common w i j l ∧ ∀ t, t< 2^k → Common w i j t → t≤ l := by
  induction k generalizing i j with
  | zero =>
    simp only [extend,pow_zero]
    refine ⟨by decide,⟨by simpa using hi,by simpa using hj,by simp [slice]⟩,?_⟩
    intro t cap _; change t≤ 0; simpa using cap
  | succ k ih =>
    let d := 2^k
    have dp : 0< d := by dsimp [d]; positivity
    have pow : 2^(k+1)=d+d := by simp [d,pow_succ,Nat.mul_two]
    by_cases yes : query k i j=true
    · have matchD := (correct k i j).mp yes
      obtain ⟨fit,legal,longest⟩ := ih (i+d) (j+d) matchD.1 matchD.2.1
      simp only [extend,if_pos yes,pow]
      change d+extend query k (i+d) (j+d)<d+d ∧ Common w i j (d+extend query k (i+d) (j+d)) ∧ _
      change extend query k (i+d) (j+d)<d at fit
      refine ⟨by change d+_< d+d; omega,(common_add w i j d _).mpr ⟨matchD,legal⟩,?_⟩
      intro t cap h
      by_cases short : t≤ d
      · change t≤ d+_; omega
      · have equal := (common_add w i j d (t-d)).mp (by simpa only [show d+(t-d)=t by omega] using h)
        have bound := longest (t-d) (by change t-d< d; omega) equal.2
        calc
          t = d+(t-d) := by omega
          _ ≤ d+extend query k (i+d) (j+d) := Nat.add_le_add_left bound d
    · have noD : ¬Common w i j d := fun h => yes ((correct k i j).mpr h)
      obtain ⟨fit,legal,longest⟩ := ih i j hi hj
      simp only [extend,if_neg yes,pow]
      refine ⟨by change _< d+d; change _< d at fit; omega,legal,?_⟩
      intro t _ h
      apply longest t _ h
      change t< d
      by_contra! large
      exact noD (h.shorten large)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SuffixDoubling
section
namespace BackreferenceMatching.SubstringIndex
variable {α β : Type} [LinearOrder α] [LinearOrder β]
theorem lex_cut (u v : List α) (m : ℕ) :
    u< v ↔ u.take m< v.take m ∨ (u.take m=v.take m ∧ u.drop m< v.drop m) := by
  induction m generalizing u v with
  | zero => simp
  | succ m ih =>
    cases u with
    | nil => cases v <;> simp
    | cons a u =>
      cases v with
      | nil => simp
      | cons b v =>
        simp only [List.take_succ_cons,List.drop_succ_cons,List.cons_lt_cons_iff,List.cons.injEq]
        rw [ih u v]
        tauto
/-- The first location of a key in sorted order, numbered from one so
that rank zero represents the empty suffix. -/
def ordinal {n : ℕ} (key : Fin n → β) (i : Fin n) :=
  (Finset.univ.filter (fun j => key j< key i)).card+1
theorem ordinal_pos {n : ℕ} (key : Fin n → β) (i : Fin n) : 0< ordinal key i := Nat.zero_lt_succ ..
theorem ordinal_bound {n : ℕ} (key : Fin n → β) (i : Fin n) : ordinal key i≤ n := by
  let S := Finset.univ.filter (fun j => key j< key i)
  have strict : S ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _)
    |>.mpr ⟨i,Finset.mem_univ _,by simp [S]⟩
  have lower : S.card<n := by simpa using Finset.card_lt_card strict
  change S.card+1≤n
  omega
theorem ordinal_eq {n : ℕ} (key : Fin n → β) (i j : Fin n) (h : key i=key j) : ordinal key i=ordinal key j := by
  simp [ordinal,h]
theorem ordinal_lt {n : ℕ} (key : Fin n → β) (i j : Fin n) : ordinal key i< ordinal key j ↔ key i< key j := by
  have imp (a b : Fin n) (lt : key a< key b) : ordinal key a< ordinal key b := by
    let S := Finset.univ.filter (fun j => key j< key a)
    let T := Finset.univ.filter (fun j => key j< key b)
    have sub : S⊆T := by intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans lt⟩
    have strict : S ⊂ T := (Finset.ssubset_iff_of_subset sub).mpr ⟨a,by simp [T,lt],by simp [S]⟩
    change S.card+1< T.card+1
    exact Nat.succ_lt_succ (Finset.card_lt_card strict)
  constructor
  · intro h
    rcases lt_trichotomy (key i) (key j) with lt|eq|gt
    · exact lt
    · exact (ne_of_lt h (ordinal_eq key i j eq)).elim
    · exact (asymm h (imp _ _ gt)).elim
  · exact imp i j
def rankAt {n : ℕ} (rank : Fin n → ℕ) (i : ℕ) := if h : i< n then rank ⟨i,h⟩ else 0
/-- Lexicographic comparisons split at one common depth even when one of
the suffixes ends halfway through its first block. -/
theorem doubled_order (w : List α) (m i j : ℕ) :
    slice w i (m+m)< slice w j (m+m) ↔
      slice w i m< slice w j m ∨ (slice w i m=slice w j m ∧ slice w (i+m) m< slice w (j+m) m) := by
  have front (a : ℕ) : (slice w a (m+m)).take m=slice w a m := by simp [slice,List.take_take]
  have back (a : ℕ) : (slice w a (m+m)).drop m=slice w (a+m) m := by simp [slice,List.drop_take,List.drop_drop,Nat.add_comm]
  rw [lex_cut _ _ m,front,front,back,back]
/-- Packing two integer keys permits radix sorting by two stable passes. -/
theorem packed_lt (B x y z t : ℕ) (hy : y< B) (ht : t< B) :
    x*B+y< z*B+t ↔ x< z ∨ (x=z ∧ y< t) := by
  have sep (u v a : ℕ) (uv : u< v) (small : a< B) : u*B+a< v*B := by
    have h := Nat.mul_le_mul_right B uv
    rw [Nat.succ_mul] at h
    omega
  rcases lt_trichotomy x z with l|eq|r
  · have h := sep x z y l hy; simp [l]; omega
  · subst z; simp
  · have h := sep z x t r ht; omega
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- The first n usable array cells, indexed by a finite set. -/
structure Window (s : Env) (key : String) (n : ℕ) (words : Fin n → ℕ) : Prop where
  size : n≤ (s.arrs key).length
  get : ∀ i : Fin n, (s.arrs key)[i.val]?=some (words i)
def countBody : Com :=
  let key := Lax808846Proofs.Imp.Expr.get "tag" (.var "index")
  .store "hist" key (.add (.get "hist" key) (.lit 1))
def countCode : Com := forRange "index" "length" countBody
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixOffsets
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def offsetsBody : Com := .seq (.assign "saved" (.get "hist" (.var "index")))
  (.seq (.store "hist" (.var "index") (.var "sum"))
        (.assign "sum" (.add (.var "sum") (.var "saved"))))
def offsetsCode : Com := .seq (.assign "sum" (.lit 0)) (forRange "index" "radix" offsetsBody)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPlacement
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def placeBody : Com :=
  .seq (.assign "bucket" (.get "tag" (.var "index")))
    (.seq (.assign "cursor" (.get "hist" (.var "bucket")))
      (.seq (.store "sorted" (.var "cursor") (.get "payload" (.var "index")))
        (.store "hist" (.var "bucket") (.add (.var "cursor") (.lit 1)))))
def placeCode := forRange "index" "length" placeBody
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.ArrayTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
def tabulate (dst : String) (addr value : Lax808846Proofs.Imp.Expr) :=
  forRange "index" "length" (.store dst addr value)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ArrayGather
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
variable {B n : ℕ} {dst : String} {s : Env}
def copyRange (srcName dstName : String) := tabulate dstName (.var "index") (.get srcName (.var "index"))
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ArrayRows
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
def Rows {n : ℕ} (s : Env) (bank : String) (f : ℕ → Fin n → ℕ) (rows : ℕ) :=
  ∀ k, k < rows → ∀ i : Fin n, (s.arrs bank)[k*n+i.val]?=some (f k i)
def copyRow (src bank : String) := tabulate bank (.add (.var "rowStart") (.var "index")) (.get src (.var "index"))
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.LogTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def logBody : Com := .ite (.lt (.var "index") (.lit 2))
  (.store "logs" (.var "index") (.lit 0))
  (.store "logs" (.var "index") (.add (.get "logs" (.div (.var "index") (.lit 2))) (.lit 1)))
def logCode := forRange "index" "logCount" logBody
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RangeMatrixIndex
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
def logCapacity (n : ℕ) := 2^(n.log2+1)
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.Periodicity
section
namespace BackreferenceMatching
variable {α σ : Type}
def copies (n : ℕ) (θ : List α) := (List.replicate n θ).flatten
theorem copies_add (n k : ℕ) (θ : List α) :
    copies (n+k) θ = copies n θ ++ copies k θ := by
  simp only [copies,List.replicate_add,List.flatten_append]
end BackreferenceMatching
end

-- BackreferenceMatching.RepeatedSubstring
section
namespace BackreferenceMatching
namespace Repetition
variable {A : Type}
@[simp] theorem copies_zero (u : List A) : copies 0 u = [] := rfl
@[simp] theorem copies_succ (n : ℕ) (u : List A) : copies (n+1) u = u ++ copies n u := by
  simp [copies,List.replicate_succ]
@[simp] theorem copies_length (n : ℕ) (u : List A) : (copies n u).length = n*u.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih,Nat.succ_mul,Nat.add_comm]
/-- Equal prefixes of adjacent suffixes imply all whole blocks in the
interval agree. This also covers block length zero. -/
theorem take_power {s : List A} (k p : ℕ)
    (heq : s.take (k*p) = (s.drop p).take (k*p)) :
    s.take ((k+1)*p) = copies (k+1) (s.take p) := by
  have all (j : ℕ) (hj : j ≤ k+1) : s.take (j*p) = copies j (s.take p) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : j*p ≤ k*p := Nat.mul_le_mul_right _ (by omega)
      have hshort := congrArg (List.take (j*p)) heq
      simp only [List.take_take,Nat.min_eq_left hle] at hshort
      rw [Nat.succ_mul,Nat.add_comm,copies_succ,← ih (by omega),hshort]
      exact List.take_add
  exact all _ le_rfl
end Repetition
end BackreferenceMatching
end

-- BackreferenceMatching.MaximalLocalPowers
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
theorem copies_one (u : List α) : copies 1 u = u := by simp
def Primitive (u : List α) : Prop :=
  u ≠ [] ∧ ¬ ∃ (v : List α) (r : ℕ), 2 ≤ r ∧ u=copies r v
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PrimitiveRoots
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
theorem copies_period (u : List α) (n : ℕ) : (copies n u).HasPeriod u.length := by
  cases n with
  | zero => simp [List.HasPeriod]
  | succ n =>
    have ht : (copies (n+1) u).take u.length = u := by rw [copies_succ]; simp
    rw [List.HasPeriod,ht]
    refine ⟨u,?_⟩
    calc
      copies (n+1) u ++ u = copies ((n+1)+1) u := by rw [copies_add (n+1) 1 u,copies_one]
      _ = u ++ copies (n+1) u := copies_succ _ _
theorem copies_of_exact_period (u : List α) (p k : ℕ) (hp : u.HasPeriod p) (hlen : u.length=k*p) :
    u=copies k (u.take p) := by
  cases k with
  | zero =>
    have : u=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [this]
  | succ k =>
    have hdrop : (u.drop p).length=k*p := by simp [hlen,Nat.succ_mul]
    have h := List.prefix_iff_eq_take.mp (hp.drop_prefix p)
    rw [hdrop] at h
    have he : u.take (k*p) = (u.drop p).take (k*p) := by
      calc
        _ = u.drop p := h.symm
        _ = _ := by rw [←hdrop,List.take_length]
    have power := take_power k p he
    rwa [←hlen,List.take_length] at power
theorem Primitive.period_dvd {u : List α} (hu : Primitive u) {p : ℕ} (hp : u.HasPeriod p)
    (hdiv : p ∣ u.length) : p=u.length := by
  obtain ⟨k,hlen⟩ := hdiv
  have hlen' : u.length=k*p := by rw [hlen,Nat.mul_comm]
  have eq := copies_of_exact_period u p k hp hlen'
  have hpos := List.length_pos_iff.mpr hu.1
  have hk : k≠0 := by rintro rfl; simp at hlen'; omega
  have hsmall : ¬2≤k := fun h => hu.2 ⟨u.take p,k,h,eq⟩
  have : k=1 := by omega
  simpa [this] using hlen'.symm
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodGrid
section
namespace BackreferenceMatching.Repetition
/-- The first multiple of p inside any interval of p consecutive positions. -/
def gridAfter (i p : ℕ) := (if i%p=0 then i/p else i/p+1)*p
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBands
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
def Agrees (w : List α) (p i : ℕ) : Prop := i+p< w.length ∧ w[i]?=w[i+p]?
/-- A maximal interval of successful character comparisons at distance p.
Its periodic substring ends p characters after the right endpoint. -/
structure AgreementBand (w : List α) (p : ℕ) where
  lo : ℕ
  hi : ℕ
  order : lo≤ hi
  agrees : ∀ i, lo≤ i → i< hi → Agrees w p i
  leftStop : lo=0 ∨ ¬Agrees w p (lo-1)
  rightStop : ¬Agrees w p hi
/-- The number of consecutive matches immediately before a boundary. -/
def LeftExtent (w : List α) (p b l : ℕ) : Prop :=
  l≤ b ∧ (∀ i, b-l≤ i → i< b → Agrees w p i) ∧ (l=b ∨ ¬Agrees w p (b-l-1))
/-- The number of consecutive matches at and after a boundary. -/
def RightExtent (w : List α) (p b r : ℕ) : Prop :=
  (∀ i, b≤ i → i< b+r → Agrees w p i) ∧ ¬Agrees w p (b+r)
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBandPowers
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
theorem slice_point (w : List α) (a m j : ℕ) (hj : j< m) :
    (slice w a m)[j]?=w[a+j]? := by rw [slice,List.getElem?_take_of_lt hj,List.getElem?_drop]
theorem shift_slices (w : List α) (a m p : ℕ) (fits : a+m+p≤ w.length) :
    slice w a m=slice w (a+p) m ↔ ∀ x, a≤ x → x< a+m → Agrees w p x := by
  constructor
  · intro eq x low high
    have h : x-a< m := by omega
    have cell := congrArg (fun t : List α => t[x-a]?) eq
    rw [slice_point _ _ _ _ h,slice_point _ _ _ _ h] at cell
    exact ⟨by omega,by simpa only [show a+(x-a)=x by omega,show a+p+(x-a)=x+p by omega] using cell⟩
  · intro chars
    apply List.ext_getElem?
    intro j
    by_cases h : j< m
    · rw [slice_point _ _ _ _ h,slice_point _ _ _ _ h,show a+p+j=a+j+p by omega]
      exact (chars (a+j) (by omega) (by omega)).2
    · rw [List.getElem?_eq_none (by simp [slice]; omega),List.getElem?_eq_none (by simp [slice]; omega)]
namespace LocalPower
end LocalPower
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PrimitiveRotations
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
/-- If a cyclic shift fixes the root, the doubled root has that shift as an
ordinary period. Doubling makes the cyclic boundary internal. -/
private theorem square_shift_period {u : List α} {k : ℕ} (hu : u≠[]) (eq : u.rotate k=u) :
    (u++u).HasPeriod k := by
  have npos := List.length_pos_iff.mpr hu
  have pn : (u++u).HasPeriod u.length := by simpa [copies_succ] using copies_period u 2
  have cyclic (i : ℕ) (hi : i < u.length) : u[i]?=u[(i+k)%u.length]? := by
    calc
      _ = (u.rotate k)[i]? := congrArg (fun s : List α => s[i]?) eq.symm
      _ = _ := List.getElem?_rotate hi
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  have h₁ : i < (u++u).length := by omega
  have h₂ : i+k < (u++u).length := by omega
  have a := Nat.mod_lt i npos
  have b := Nat.mod_lt (i+k) npos
  calc
    (u++u)[i]?=(u++u)[i%u.length]? := (pn.getElem?_mod _ _ _ h₁).symm
    _ = u[i%u.length]? := List.getElem?_append_left a
    _ = u[(i+k)%u.length]? := by simpa only [Nat.mod_add_mod] using cyclic _ a
    _ = (u++u)[(i+k)%u.length]? := (List.getElem?_append_left b).symm
    _ = (u++u)[i+k]? := pn.getElem?_mod _ _ _ h₂
theorem Primitive.rotation_injective {u : List α} (hu : Primitive u) :
    Function.Injective (fun i : Fin u.length => u.rotate i.val) := by
  have noShift (i j : Fin u.length) (lt : i.val < j.val) (same : u.rotate i.val=u.rotate j.val) : False := by
    let k := j.val-i.val
    have hk : 0 < k := by dsimp [k]; omega
    have kl : k < u.length := by have := j.isLt; dsimp [k]; omega
    have invariant : u.rotate k=u := by
      apply (List.rotate_eq_rotate (n := i.val)).mp
      rw [List.rotate_rotate,show k+i.val=j.val by dsimp [k]; omega]
      exact same.symm
    have per := square_shift_period hu.1 invariant
    have pn : (u++u).HasPeriod u.length := by simpa [copies_succ] using copies_period u 2
    have gcdP := pn.gcd per (by simp only [List.length_append]; omega)
    have pref : u <+: u++u := ⟨u,rfl⟩
    have eq := hu.period_dvd (gcdP.infix pref.isInfix) (Nat.gcd_dvd_left _ _)
    have := Nat.gcd_le_right u.length hk
    omega
  intro i j h
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact (noShift i j lt h).elim
  · exact Fin.ext eq
  · exact (noShift j i gt h.symm).elim
private theorem root_shift (v : List α) (k : ℕ) :
    (copies (k+1) v).rotate v.length=copies (k+1) v := by
  calc
    _ = (v++copies k v).rotate v.length := congrArg (fun l : List α => l.rotate v.length) (copies_succ ..)
    _ = copies k v++v := List.rotate_append_length_eq _ _
    _ = _ := by rw [copies_add k 1,copies_one]
/-- A nonprimitive word repeats every one of its cyclic rotations. Hence it
suffices to test uniqueness of the least rotation in a suffix-order range. -/
theorem primitive_iff_unique_rotation {u : List α} (i : Fin u.length) :
    Primitive u ↔ ∀ j : Fin u.length, u.rotate j.val=u.rotate i.val → j=i := by
  constructor
  · intro hu j he
    exact hu.rotation_injective he
  · intro unique
    have hlen : 0 < u.length := i.pos
    refine ⟨List.length_pos_iff.mp hlen,?_⟩
    rintro ⟨v,k,hk,eq⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have len : u.length=(k+1)*v.length := by rw [eq,copies_length]
    have vp : 0 < v.length := by
      by_contra! hn
      have : v.length=0 := by omega
      rw [this,Nat.mul_zero] at len
      omega
    have short : v.length < u.length := by nlinarith [Nat.mul_le_mul_right v.length hk]
    have cycle : u.rotate v.length=u := by simpa only [eq] using root_shift v k
    let j : Fin u.length := ⟨(i.val+v.length)%u.length,Nat.mod_lt _ hlen⟩
    have same : u.rotate j.val=u.rotate i.val := by
      change u.rotate ((i.val+v.length)%u.length)=_
      rw [List.rotate_mod,Nat.add_comm,←List.rotate_rotate,cycle]
    have index := congrArg Fin.val (unique j same)
    change (i.val+v.length)%u.length=i.val at index
    have bound := i.isLt
    by_cases le : i.val+v.length < u.length
    · rw [Nat.mod_eq_of_lt le] at index; omega
    · rw [Nat.mod_eq_sub_mod (by omega : u.length ≤ i.val+v.length),
        Nat.mod_eq_of_lt (by omega : i.val+v.length-u.length < u.length)] at index
      omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SuffixRange
section
namespace BackreferenceMatching.SubstringIndex
variable {α : Type} [LinearOrder α]
theorem prefix_convex (s x y z : List α) (hx : s <+: x) (hz : s <+: z) (lower : x≤ y) (upper : y≤ z) : s <+: y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hz
  induction s generalizing y with
  | nil => exact List.nil_prefix ..
  | cons a s ih =>
    cases y with
    | nil =>
      rcases lt_or_eq_of_le lower with bad|bad <;> cases bad
    | cons b y =>
      have heads {c e : α} {u v : List α} (h : c::u ≤ e::v) : c≤ e := by
        rcases lt_or_eq_of_le h with lt|eq
        · exact List.head_le_of_lt lt
        · exact (List.cons.inj eq).1.le
      have tails {u v : List α} (h : a::u ≤ a::v) : u≤v := by
        rcases lt_or_eq_of_le h with lt|eq
        · exact (List.cons_lt_cons_self.mp lt).le
        · exact (List.cons.inj eq).2.le
      have l : a≤ b := heads lower
      have h : b≤ a := heads upper
      obtain rfl := le_antisymm l h
      obtain ⟨tail,eq⟩ := ih y (tails lower) (tails upper)
      exact ⟨tail,congrArg (List.cons a) eq⟩
def SamePrefix (x y : List α) (l : ℕ) : Prop := l≤ x.length ∧ l≤ y.length ∧ x.take l=y.take l
theorem SamePrefix.trans {u v w : List α} {l : ℕ} (a : SamePrefix u v l) (b : SamePrefix v w l) :
    SamePrefix u w l := ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩
theorem common_suffixes {w : List α} {i j l : ℕ} (hi : i≤ w.length) (hj : j≤ w.length) :
    Common w i j l ↔ SamePrefix (w.drop i) (w.drop j) l := by
  simp only [Common,SamePrefix,List.length_drop,slice]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by omega,by omega,c⟩
/-- At a fixed prefix length the sorted suffixes with that prefix form a
single interval. Hence one minimum over consecutive LCPs answers a query. -/
theorem adjacent_prefixes (words : ℕ → List α) (lo hi : ℕ) (lt : lo< hi) (l : ℕ)
    (sorted : ∀ i j, lo≤ i → i≤ j → j≤ hi → words i≤ words j) :
    SamePrefix (words lo) (words hi) l ↔ ∀ j, lo≤ j → j< hi → SamePrefix (words j) (words (j+1)) l := by
  constructor
  · rintro ⟨fit,_,eq⟩
    let s := (words lo).take l
    have sl : s.length=l := by simp [s,Nat.min_eq_left fit]
    have first : s <+: words lo := List.take_prefix ..
    have last : s <+: words hi := by change (words lo).take l <+: _ ; rw [eq]; exact List.take_prefix ..
    have span (i : ℕ) (h₁ : lo≤ i) (h₂ : i≤ hi) : s <+: words i :=
      prefix_convex s _ _ _ first last (sorted lo i (by omega) h₁ h₂) (sorted i hi h₁ h₂ (by omega))
    intro i a b
    have u := span i a (by omega)
    have v := span (i+1) (by omega) (by omega)
    have x := List.prefix_iff_eq_take.mp u
    have y := List.prefix_iff_eq_take.mp v
    rw [sl] at x y
    exact ⟨sl ▸ u.length_le,sl ▸ v.length_le,x.symm.trans y⟩
  · intro step
    have aux (d : ℕ) (pos : 0< d) (endOK : lo+d≤ hi) : SamePrefix (words lo) (words (lo+d)) l := by
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases z : d=0
        · simpa [z] using step lo (by omega) lt
        · exact (ih (by omega) (by omega)).trans (step (lo+d) (by omega) (by omega))
    simpa only [show lo+(hi-lo)=hi by omega] using aux (hi-lo) (by omega) (by omega)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.BandRotations
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
theorem in_square (u : List α) (t : ℕ) (ht : t≤ u.length) :
    slice (u++u) t u.length=u.rotate t := by
  rw [List.rotate_eq_drop_append_take ht,slice,List.drop_append_of_le_length ht]
  rw [List.take_append]
  have small : (u.drop t).length≤ u.length := by simp
  rw [List.take_of_length_le small]
  simp [show u.length-(u.length-t)=t by omega]
theorem slice_nested (w : List α) (a m i j : ℕ) (room : i+j≤ m) :
    slice (slice w a m) i j=slice w (a+i) j := by
  simp [slice,List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left (show j≤ m-i by omega),Nat.add_comm]
/-- All root candidates of a band are rotations of its first root. A single
primitivity check therefore applies to every alignment that it generates. -/
theorem band_rotations {w : List α} {p : ℕ} (A : AgreementBand w p) (hp : 0< p) (wide : A.lo+p≤ A.hi)
    (t : ℕ) (ht : t< p) :
    slice w (A.lo+t) p=(slice w A.lo p).rotate t := by
  let lo := A.lo
  have last := (A.agrees (lo+p-1) (by change A.lo≤ lo+p-1; dsimp [lo]; omega) (by dsimp [lo]; omega)).1
  have fit : lo+p+p≤ w.length := by omega
  let root := slice w lo p
  have rl : root.length=p := by simp [root,slice]; omega
  have shift := (shift_slices w lo p p fit).mpr (fun x a b => A.agrees x a (by dsimp [lo] at b; omega))
  have square : slice w lo (p+p)=root++root := by
    change slice w lo (p+p)=slice w lo p++slice w lo p
    conv_rhs => arg 2; rw [shift]
    simp [slice,List.take_add,List.drop_drop,Nat.add_comm]
  change slice w (lo+t) p=root.rotate t
  rw [←slice_nested w lo (p+p) t p (by omega),square,←rl]
  exact in_square root t (by omega)
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.GridExtensions
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice Common)
variable {α : Type}
def Longest (w : List α) (i j l : ℕ) : Prop := Common w i j l ∧ ∀ m, Common w i j m → m≤ l
private theorem first_mismatch {w : List α} {a b l : ℕ} (long : Longest w a b l) :
    ¬(a+l< w.length ∧ b+l< w.length ∧ w[a+l]?=w[b+l]?) := by
  rintro ⟨al,bl,same⟩
  have one : Common w (a+l) (b+l) 1 := by
    refine ⟨by omega,by omega,?_⟩
    simp [slice,List.take_one,List.getElem?_eq_getElem al,List.getElem?_eq_getElem bl] at same ⊢
    exact same
  have longer := long.2 (l+1) ((SubstringIndex.common_add w a b l 1).mpr ⟨long.1,one⟩)
  omega
private theorem longest_at {w : List α} {a b l j : ℕ} (long : Longest w a b l) (h : j< l) : w[a+j]?=w[b+j]? := by
  have eq := congrArg (fun z : List α => z[j]?) long.1.2.2
  rwa [slice_point w a l j h,slice_point w b l j h] at eq
theorem right_from_lce {w : List α} {b p r : ℕ} (long : Longest w b (b+p) r) : RightExtent w p b r := by
  obtain ⟨a,h,_⟩ := long.1
  constructor
  · intro i low high
    have eq := longest_at long (show i-b< r by omega)
    exact ⟨by omega,by simpa only [show b+(i-b)=i by omega,show b+p+(i-b)=i+p by omega] using eq⟩
  · intro agree
    apply first_mismatch long
    exact ⟨by have := agree.1; omega,by have := agree.1; omega,by simpa [Nat.add_right_comm] using agree.2⟩
private theorem reverse_cell (w : List α) (i : ℕ) (h : i< w.length) : w.reverse[w.length-i-1]?=w[i]? := by
  have ix : w.length-i-1< w.reverse.length := by simp; omega
  rw [List.getElem?_eq_getElem ix,List.getElem?_eq_getElem h,List.getElem_reverse]
  congr 2 <;> omega
theorem left_from_reverse_lce {w : List α} {b p l : ℕ} (inside : b+p≤ w.length)
    (long : Longest w.reverse (w.length-b) (w.length-(b+p)) l) : LeftExtent w p b l := by
  let n := w.length
  have ndef : w.reverse.length=n := List.length_reverse
  have lim := long.1.1
  change n-b+l≤ w.reverse.length at lim
  rw [ndef] at lim
  have lb : l≤ b := by dsimp [n] at lim; omega
  refine ⟨lb,?_,?_⟩
  · intro i low high
    have eq := longest_at long (show b-i-1< l by omega)
    have ai : w.length-b+(b-i-1)=w.length-i-1 := by omega
    have bi : w.length-(b+p)+(b-i-1)=w.length-(i+p)-1 := by omega
    rw [ai,bi,reverse_cell w i (by omega),reverse_cell w (i+p) (by omega)] at eq
    exact ⟨by omega,eq⟩
  · by_cases eq : l=b
    · exact Or.inl eq
    · right
      intro last
      let i := b-l-1
      have ai : w.length-b+l=w.length-i-1 := by dsimp [i]; omega
      have bi : w.length-(b+p)+l=w.length-(i+p)-1 := by dsimp [i]; omega
      apply first_mismatch long
      refine ⟨by simp; omega,by simp; omega,?_⟩
      rw [ai,bi,reverse_cell w i (by dsimp [i]; omega),reverse_cell w (i+p) last.1]
      exact last.2
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PowerProbes
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
structure PowerIndex (w : List α) where
  left : ℕ → ℕ → ℕ
  right : ℕ → ℕ → ℕ
  isPrimitive : ℕ → ℕ → Bool
  left_ok : ∀ p b, b+p≤ w.length → LeftExtent w p b (left p b)
  right_ok : ∀ p b, b+p≤ w.length → RightExtent w p b (right p b)
  primitive_ok : ∀ p (A : AgreementBand w p), 0< p → A.lo+p≤ A.hi →
    (isPrimitive A.lo p=true ↔ Primitive (slice w A.lo p))
structure PowerRecord where
  start : ℕ
  period : ℕ
  exponent : ℕ
  deriving DecidableEq
def alignments (lo hi p : ℕ) := (List.range (min p (hi-lo-p+1))).map (lo+·)
def probeRecords {w : List α} (D : PowerIndex w) (p b : ℕ) : List PowerRecord :=
  let lo := b-D.left p b
  let hi := b+D.right p b
  if b+p≤ w.length ∧ b=gridAfter lo p ∧ lo+p≤ hi ∧ D.isPrimitive lo p=true then
    (alignments lo hi p).map fun i => ⟨i,p,(hi-i)/p+1⟩
  else []
def records {w : List α} (D : PowerIndex w) :=
  (List.range w.length).flatMap fun u =>
    let p := u+1
    (List.range (w.length/p+1)).flatMap fun z => probeRecords D p (z*p)
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SuffixMinTable
section
namespace BackreferenceMatching.SubstringIndex
/-- Row k stores the minimum on each interval of length 2^k. -/
def minLevel (values : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => values i
  | k+1,i => min (minLevel values k i) (minLevel values k (i+2^k))
theorem min_level_spec (values : ℕ → ℕ) (t k i : ℕ) :
    t ≤ minLevel values k i ↔ ∀ a, i ≤ a → a < i+2^k → t ≤ values a := by
  induction k generalizing i with
  | zero =>
    change (t≤ values i) ↔ _
    constructor
    · intro h a low high
      have eq : a=i := by simp only [pow_zero] at high; omega
      rwa [eq]
    · intro h; exact h i (by omega) (by simp)
  | succ k ih =>
    have power : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    simp only [minLevel,le_min_iff,ih,power]
    constructor
    · rintro ⟨l,r⟩ a lo hi
      by_cases before : a< i+2^k
      · exact l a lo before
      · exact r a (by omega) (by omega)
    · intro all
      exact ⟨fun a l h => all a l (by omega),fun a l h => all a (by omega) (by omega)⟩
def intervalMin (values : ℕ → ℕ) (a b : ℕ) :=
  let k := (b-a).log2
  min (minLevel values k a) (minLevel values k (b-2^k))
theorem interval_min_spec (values : ℕ → ℕ) {a b : ℕ} (ab : a< b) (t : ℕ) :
    t≤ intervalMin values a b ↔ ∀ i, a≤ i → i< b → t≤ values i := by
  let k := (b-a).log2
  let d := 2^k
  have small : d≤ b-a := Nat.log2_self_le (by omega)
  have cover : b-a < d+d := by
    have h := Nat.lt_log2_self (n := b-a)
    simpa only [d,k,pow_succ,Nat.mul_two] using h
  unfold intervalMin
  rw [le_min_iff,min_level_spec,min_level_spec]
  change (∀ i, a≤ i → i< a+d → t≤ values i) ∧ (∀ i, b-d≤ i → i< b-d+d → t≤ values i) ↔ _
  constructor
  · rintro ⟨first,last⟩ i low high
    by_cases before : i< a+d
    · exact first i low before
    · exact last i (by omega) (by omega)
  · intro all
    exact ⟨fun i low high => all i low (by omega),fun i low high => all i (by omega) (by omega)⟩
variable {α : Type} [LinearOrder α]
/-- Two precomputed minima suffice for the longest common prefix of any
two distinct suffixes, using one LCP value per consecutive pair of ranks. -/
theorem ranked_lcp (w : List α) (order adjacent : ℕ → ℕ) (a b : ℕ) (lt : a< b)
    (valid : ∀ i, a≤ i → i≤ b → order i≤ w.length)
    (sorted : ∀ i j, a≤ i → i≤ j → j≤ b → w.drop (order i)≤ w.drop (order j))
    (heights : ∀ j, a≤ j → j< b → ∀ m, m≤ adjacent j ↔ Common w (order j) (order (j+1)) m)
    (t : ℕ) : t≤ intervalMin adjacent a b ↔ Common w (order a) (order b) t := by
  rw [interval_min_spec adjacent lt,common_suffixes (valid a (by omega) (by omega)) (valid b (by omega) (by omega)),
    adjacent_prefixes (fun i => w.drop (order i)) a b lt t sorted]
  constructor
  · intro h j low high
    exact (common_suffixes (valid j low (by omega)) (valid (j+1) (by omega) (by omega))).mp
      ((heights j low high t).mp (h j low high))
  · intro h j low high
    exact (heights j low high t).mpr ((common_suffixes (valid j low (by omega)) (valid (j+1) (by omega) (by omega))).mpr
      (h j low high))
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SuffixRanks
section
namespace BackreferenceMatching.SubstringIndex
def radixBase {q : ℕ} (w : List (Fin q)) := q+w.length+1
def pairRank {q : ℕ} (w : List (Fin q)) (m : ℕ) (rank : Fin w.length → ℕ) (i : Fin w.length) :=
  rank i*radixBase w + rankAt rank (i.val+m)
def ranks {q : ℕ} (w : List (Fin q)) : ℕ → Fin w.length → ℕ
  | 0,i => w[i.val].val+1
  | k+1,i => ordinal (pairRank w (2^k) (ranks w k)) i
theorem rank_positive {q : ℕ} (w : List (Fin q)) (k : ℕ) (i : Fin w.length) : 0< ranks w k i := by
  cases k with
  | zero => exact Nat.zero_lt_succ ..
  | succ k => exact ordinal_pos _ _
theorem rank_bounded {q : ℕ} (w : List (Fin q)) (k i : ℕ) : rankAt (ranks w k) i< radixBase w := by
  unfold rankAt
  split
  · rename_i h
    cases k with
    | zero =>
      have c := w[i].isLt
      change w[i].val+1< q+w.length+1; omega
    | succ k =>
      have len := ordinal_bound (pairRank w (2^k) (ranks w k)) ⟨i,h⟩
      change ordinal (pairRank w (2^k) (ranks w k)) ⟨i,h⟩ < q+w.length+1; omega
  · unfold radixBase; omega
private theorem signs {α β : Type} [LinearOrder α] [LinearOrder β] {f : ℕ → α} {g : ℕ → β}
    (lt : ∀ i j, f i< f j ↔ g i< g j) (i j : ℕ) : f i=f j ↔ g i=g j := by
  constructor
  · intro eq
    apply le_antisymm
    · exact le_of_not_gt fun bad => (ne_of_lt ((lt j i).mpr bad)) eq.symm
    · exact le_of_not_gt fun bad => (ne_of_lt ((lt i j).mpr bad)) eq
  · intro eq
    apply le_antisymm
    · exact le_of_not_gt fun bad => (ne_of_lt ((lt j i).mp bad)) eq.symm
    · exact le_of_not_gt fun bad => (ne_of_lt ((lt i j).mp bad)) eq
private theorem across_end {q : ℕ} (w : List (Fin q)) (k : ℕ)
    (inside : ∀ i j : Fin w.length, ranks w k i< ranks w k j ↔ slice w i.val (2^k)< slice w j.val (2^k))
    (i j : ℕ) :
    rankAt (ranks w k) i< rankAt (ranks w k) j ↔ slice w i (2^k)< slice w j (2^k) := by
  have absent (a : ℕ) (h : ¬a< w.length) : slice w a (2^k)=[] := by simp [slice,List.drop_eq_nil_of_le (by omega : w.length≤ a)]
  have live (a : ℕ) (h : a< w.length) : []< slice w a (2^k) := by
    have len : 0< (slice w a (2^k)).length := by
      simp only [slice,List.length_take,List.length_drop,lt_min_iff]
      exact ⟨by positivity,by omega⟩
    cases eq : slice w a (2^k) with
    | nil => rw [eq] at len; contradiction
    | cons b t => exact List.nil_lt_cons ..
  by_cases fi : i< w.length <;> by_cases fj : j< w.length
  · simpa [rankAt,fi,fj] using inside ⟨i,fi⟩ ⟨j,fj⟩
  · rw [absent j fj]; simp [rankAt,fi,fj]
  · simp [rankAt,fi,fj,absent i fi,live j fj,rank_positive]
  · simp [rankAt,fi,fj,absent i fi,absent j fj]
theorem rank_order {q : ℕ} (w : List (Fin q)) (k i j : ℕ) :
    rankAt (ranks w k) i< rankAt (ranks w k) j ↔ slice w i (2^k)< slice w j (2^k) := by
  induction k generalizing i j with
  | zero =>
    apply across_end
    intro u v
    simp [ranks,slice,List.take_one,List.getElem?_eq_getElem u.isLt,List.getElem?_eq_getElem v.isLt,
      List.cons_lt_cons_iff]
  | succ k ih =>
    apply across_end
    intro u v
    let m := 2^k
    have size : 2^(k+1)=m+m := by simp [m,pow_succ,Nat.mul_two]
    rw [size,doubled_order]
    change ordinal (pairRank w m (ranks w k)) u< ordinal (pairRank w m (ranks w k)) v ↔ _
    rw [ordinal_lt]
    unfold pairRank
    rw [packed_lt _ _ _ _ _ (rank_bounded w k _) (rank_bounded w k _)]
    have a := ih u.val v.val
    have b := signs ih u.val v.val
    simp only [rankAt,dif_pos u.isLt,dif_pos v.isLt] at a b
    rw [a,b,ih]
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SuffixArray
section
namespace BackreferenceMatching.SubstringIndex
def orderKey {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) := rankAt (ranks w (w.length.log2+1)) i.val
theorem full_order {q : ℕ} (w : List (Fin q)) (i j : Fin (w.length+1)) :
    orderKey w i< orderKey w j ↔ w.drop i.val< w.drop j.val := by
  have depth := Nat.lt_log2_self (n := w.length)
  have span (a : ℕ) : slice w a (2^(w.length.log2+1))=w.drop a :=
    List.take_of_length_le (by simp; omega)
  simpa only [orderKey,span] using rank_order w (w.length.log2+1) i.val j.val
theorem order_key_bound {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) : orderKey w i≤ w.length := by
  unfold orderKey rankAt
  split
  · exact ordinal_bound _ _
  · omega
def suffixRank {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) : Fin (w.length+1) :=
  ⟨orderKey w i,Nat.lt_succ_of_le (order_key_bound w i)⟩
theorem suffix_permutation {q : ℕ} (w : List (Fin q)) : Function.Bijective (suffixRank w) := by
  apply Finite.injective_iff_bijective.mp
  intro i j same
  have eq : orderKey w i=orderKey w j := congrArg Fin.val same
  have equal : w.drop i.val=w.drop j.val := by
    rcases lt_trichotomy (w.drop i.val) (w.drop j.val) with lt|h|gt
    · exact ((ne_of_lt ((full_order w i j).mpr lt)) eq).elim
    · exact h
    · exact ((ne_of_lt ((full_order w j i).mpr gt)) eq.symm).elim
  have len := congrArg List.length equal
  simp only [List.length_drop] at len
  have a := i.isLt
  have b := j.isLt
  apply Fin.ext; omega
/-- The suffix array and its inverse. Rank zero belongs to the empty suffix. -/
noncomputable def suffixOrdering {q : ℕ} (w : List (Fin q)) : Fin (w.length+1) ≃ Fin (w.length+1) :=
  (Equiv.ofBijective (suffixRank w) (suffix_permutation w)).symm
theorem suffix_sorted {q : ℕ} (w : List (Fin q)) (i j : Fin (w.length+1)) :
    w.drop (suffixOrdering w i).val< w.drop (suffixOrdering w j).val ↔ i< j := by
  rw [←full_order]
  change (suffixRank w (suffixOrdering w i)).val< (suffixRank w (suffixOrdering w j)).val ↔ _
  have get (r : Fin (w.length+1)) : suffixRank w (suffixOrdering w r)=r :=
    (Equiv.ofBijective (suffixRank w) (suffix_permutation w)).apply_symm_apply r
  rw [get,get]; rfl
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.TwoSuffixMinima
section
namespace BackreferenceMatching.SubstringIndex
theorem min_attained (v : ℕ → ℕ) (k i : ℕ) : ∃ j, i≤ j ∧ j< i+2^k ∧ v j=minLevel v k i := by
  induction k generalizing i with
  | zero => exact ⟨i,by omega,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨a,la,ha,ea⟩ := ih i
    obtain ⟨b,lb,hb,eb⟩ := ih (i+2^k)
    have scale : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    by_cases le : minLevel v k i≤ minLevel v k (i+2^k)
    · exact ⟨a,la,by rw [scale]; omega,by simpa only [minLevel,Nat.min_eq_left le] using ea⟩
    · exact ⟨b,by omega,by rw [scale]; omega,by simpa only [minLevel,Nat.min_eq_right (le_of_not_ge le)] using eb⟩
theorem range_attained (v : ℕ → ℕ) (a b : ℕ) (lt : a< b) : ∃ j, a≤ j ∧ j< b ∧ v j=intervalMin v a b := by
  let k := (b-a).log2
  let d := 2^k
  have small : d≤ b-a := Nat.log2_self_le (by omega)
  obtain ⟨l,lo,hi,eq⟩ := min_attained v k a
  obtain ⟨r,lo',hi',eq'⟩ := min_attained v k (b-d)
  change l< a+d at hi
  change r< b-d+d at hi'
  by_cases le : minLevel v k a≤ minLevel v k (b-d)
  · exact ⟨l,lo,by omega,by change v l=min _ _; rw [Nat.min_eq_left le]; exact eq⟩
  · exact ⟨r,by omega,by omega,by change v r=min _ _; rw [Nat.min_eq_right (le_of_not_ge le)]; exact eq'⟩
/-- If one side of the minimizing position is empty, only the other
interval is queried. The caller uses a singleton test for a=b-1. -/
def runnerValue (v : ℕ → ℕ) (a best b : ℕ) :=
  if a=best then intervalMin v (best+1) b
  else if best+1=b then intervalMin v a best
  else min (intervalMin v a best) (intervalMin v (best+1) b)
theorem runner_spec (v : ℕ → ℕ) (a best b : ℕ) (more : a+1< b) (low : a≤ best) (high : best< b) (t : ℕ) :
    t≤ runnerValue v a best b ↔ ∀ j, a≤ j → j< b → j≠best → t≤ v j := by
  by_cases eq : a=best
  · rw [runnerValue,if_pos eq,interval_min_spec _ (by omega)]
    constructor
    · intro h j x y ne; exact h j (by omega) y
    · intro h j x y; exact h j (by omega) y (by omega)
  · rw [runnerValue,if_neg eq]
    by_cases last : best+1=b
    · rw [if_pos last,interval_min_spec _ (by omega)]
      constructor
      · intro h j x y ne; exact h j x (by omega)
      · intro h j x y; exact h j x (by omega) (by omega)
    · rw [if_neg last,le_min_iff,interval_min_spec _ (by omega),interval_min_spec _ (by omega)]
      constructor
      · rintro ⟨left,right⟩ j x y ne
        by_cases before : j< best
        · exact left j x before
        · exact right j (by omega) y
      · intro h; exact ⟨fun j x y => h j x (by omega) (by omega),fun j x y => h j (by omega) y (by omega)⟩
theorem runner_attained (v : ℕ → ℕ) (a best b : ℕ) (more : a+1< b) (low : a≤ best) (high : best< b) :
    ∃ j, a≤ j ∧ j< b ∧ j≠best ∧ v j=runnerValue v a best b := by
  by_cases eq : a=best
  · obtain ⟨r,x,y,e⟩ := range_attained v (best+1) b (by omega)
    exact ⟨r,by omega,y,by omega,by simpa [runnerValue,eq] using e⟩
  · obtain ⟨l,x,y,e⟩ := range_attained v a best (by omega)
    by_cases last : best+1=b
    · exact ⟨l,x,by omega,by omega,by simpa [runnerValue,eq,last] using e⟩
    · obtain ⟨r,x',y',e'⟩ := range_attained v (best+1) b (by omega)
      by_cases le : intervalMin v a best≤ intervalMin v (best+1) b
      · exact ⟨l,x,by omega,by omega,by simpa [runnerValue,eq,last,Nat.min_eq_left le] using e⟩
      · exact ⟨r,by omega,y',by omega,by simpa [runnerValue,eq,last,Nat.min_eq_right (le_of_not_ge le)] using e'⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.MinRows
section
namespace BackreferenceMatching.SubstringIndex
def padded {n : ℕ} (v : Fin n → ℕ) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else 0
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.MinRowMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def smaller (a b : Lax808846Proofs.Imp.Expr) := Lax808846Proofs.Imp.Expr.sub a (.sub a b)
def rowCell (bank : String) (j : Lax808846Proofs.Imp.Expr) :=
  Lax808846Proofs.Imp.Expr.get bank (.add (.var "rowStart") j)
def rightCell : Lax808846Proofs.Imp.Expr :=
  .sub (.var "lastPos") (.sub (.var "lastPos") (.add (.var "index") (.var "span")))
def computeMinRow (bank : String) := tabulate "minScratch" (.var "index")
  (smaller (rowCell bank (.var "index")) (rowCell bank rightCell))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def selectMin (bank : String) : Com :=
  .seq (.assign "rmqLevel" (.get "logs" (.sub (.var "end") (.var "low"))))
    (.seq (.assign "rmqWidth" (.get "powers" (.var "rmqLevel")))
      (.seq (.assign "rmqBase" (.mul (.var "rmqLevel") (.var "stride")))
        (.seq (.assign "leftVal" (.get bank (.add (.var "rmqBase") (.var "low"))))
          (.seq (.assign "rightVal" (.get bank (.add (.var "rmqBase") (.sub (.var "end") (.var "rmqWidth")))))
            (.assign "minimum" (smaller (.var "leftVal") (.var "rightVal")))))))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankedExtensions
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
def startAt {q : ℕ} (w : List (Fin q)) (r : ℕ) :=
  if h : r≤ w.length then (suffixOrdering w ⟨r,by omega⟩).val else w.length
def dyadicEqual {q : ℕ} (w : List (Fin q)) (k i j : ℕ) : Bool :=
  decide (i+2^k≤ w.length ∧ j+2^k≤ w.length ∧ rankAt (ranks w k) i=rankAt (ranks w k) j)
theorem dyadic_equal {q : ℕ} (w : List (Fin q)) (k i j : ℕ) : dyadicEqual w k i j=true ↔ Common w i j (2^k) := by
  have compare := rank_order w k i j
  have rev := rank_order w k j i
  have eq : rankAt (ranks w k) i=rankAt (ranks w k) j ↔ slice w i (2^k)=slice w j (2^k) := by
    constructor
    · intro h; apply le_antisymm <;> apply le_of_not_gt
      · exact fun lt => (ne_of_lt (rev.mpr lt)) h.symm
      · exact fun lt => (ne_of_lt (compare.mpr lt)) h
    · intro h; apply le_antisymm <;> apply le_of_not_gt
      · exact fun lt => (ne_of_lt (rev.mp lt)) h.symm
      · exact fun lt => (ne_of_lt (compare.mp lt)) h
  simp [dyadicEqual,Common,eq]
def heightAt {q : ℕ} (w : List (Fin q)) (r : ℕ) :=
  extend (dyadicEqual w) (w.length.log2+1) (startAt w r) (startAt w (r+1))
theorem start_fits {q : ℕ} (w : List (Fin q)) (r : ℕ) : startAt w r≤ w.length := by
  unfold startAt; split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · omega
theorem heights_ok {q : ℕ} (w : List (Fin q)) (r t : ℕ) :
    t≤ heightAt w r ↔ Common w (startAt w r) (startAt w (r+1)) t := by
  obtain ⟨_,valid,maximal⟩ := extend_correct w (dyadicEqual w) (dyadic_equal w) (w.length.log2+1)
    (startAt w r) (startAt w (r+1)) (start_fits ..) (start_fits ..)
  exact ⟨fun h => valid.shorten h,fun h => maximal t
    ((show t≤ w.length by have := h.1; omega).trans_lt Nat.lt_log2_self) h⟩
theorem start_sorted {q : ℕ} (w : List (Fin q)) {i j : ℕ} (h : i≤ j) (fit : j≤ w.length) :
    w.drop (startAt w i)≤ w.drop (startAt w j) := by
  by_cases eq : i=j
  · rw [eq]
  · have lt : i< j := by omega
    let a : Fin (w.length+1) := ⟨i,by omega⟩
    let b : Fin (w.length+1) := ⟨j,by omega⟩
    have comp := (suffix_sorted w a b).mpr lt
    simpa only [startAt,dif_pos (h.trans fit),dif_pos fit,a,b] using comp.le
theorem ranked_extension {q : ℕ} (w : List (Fin q)) {a b : ℕ} (lt : a< b) (endOK : b≤ w.length) :
    Repetition.Longest w (startAt w a) (startAt w b) (intervalMin (heightAt w) a b) := by
  have spec := ranked_lcp w (startAt w) (heightAt w) a b lt (fun i _ _ => start_fits w i)
    (fun i j _ ij last => start_sorted w ij (last.trans endOK)) (fun j _ _ => heights_ok w j)
  exact ⟨(spec _).mp (le_refl _),fun t h => (spec t).mpr h⟩
def rankOfStart {q : ℕ} (w : List (Fin q)) (i : ℕ) :=
  if h : i≤ w.length then (suffixRank w ⟨i,by omega⟩).val else 0
theorem rank_fits {q : ℕ} (w : List (Fin q)) (i : ℕ) : rankOfStart w i≤ w.length := by
  unfold rankOfStart; split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · omega
theorem start_rank {q : ℕ} (w : List (Fin q)) {i : ℕ} (h : i≤ w.length) : startAt w (rankOfStart w i)=i := by
  let k : Fin (w.length+1) := ⟨i,by omega⟩
  have inv : suffixOrdering w (suffixRank w k)=k :=
    (Equiv.ofBijective (suffixRank w) (suffix_permutation w)).symm_apply_apply k
  have r : rankOfStart w i=(suffixRank w k).val := by simp [rankOfStart,h,k]
  simp only [startAt,dif_pos (rank_fits w i)]
  have fin : (⟨rankOfStart w i,by have := rank_fits w i; omega⟩ : Fin (w.length+1))=suffixRank w k := Fin.ext r
  exact (congrArg (fun t => (suffixOrdering w t).val) fin).trans (congrArg Fin.val inv)
/-- LCE with precomputed rank, height and interval-minimum tables. -/
def rankLCE {q : ℕ} (w : List (Fin q)) (i j : ℕ) :=
  let a := rankOfStart w i
  let b := rankOfStart w j
  if a=b then w.length-i else intervalMin (heightAt w) (min a b) (max a b)
theorem rank_lce_correct {q : ℕ} (w : List (Fin q)) (i j : ℕ) (hi : i≤ w.length) (hj : j≤ w.length) :
    Repetition.Longest w i j (rankLCE w i j) := by
  let a := rankOfStart w i
  let b := rankOfStart w j
  have x : startAt w a=i := start_rank w hi
  have y : startAt w b=j := start_rank w hj
  change Repetition.Longest w i j
    (if a=b then w.length-i else intervalMin (heightAt w) (min a b) (max a b))
  rcases lt_trichotomy a b with lt|eq|gt
  · rw [if_neg lt.ne,Nat.min_eq_left lt.le,Nat.max_eq_right lt.le]
    have ok := ranked_extension w lt (rank_fits w j)
    rwa [x,y] at ok
  · rw [if_pos eq]
    have same : i=j := x.symm.trans ((congrArg (startAt w) eq).trans y)
    rw [←same]
    exact ⟨⟨by omega,by omega,rfl⟩,fun _ h => by have := h.1; omega⟩
  · rw [if_neg gt.ne',Nat.min_eq_right gt.le,Nat.max_eq_left gt.le]
    have ok := ranked_extension w gt (rank_fits w i)
    rw [y,x] at ok
    exact ⟨⟨ok.1.2.1,ok.1.1,ok.1.2.2.symm⟩,fun t h => ok.2 t ⟨h.2.1,h.1,h.2.2.symm⟩⟩
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SuffixQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
structure SuffixNames where
  ranks : String
  starts : String
  heights : String
  minimumRanks : String
structure SuffixTables {q : ℕ} (s : Env) (w : List (Fin q)) (names : SuffixNames) : Prop where
  rank : Window s names.ranks (w.length+1) (fun i => rankOfStart w i.val)
  order : Window s names.starts (w.length+1) (fun i => startAt w i.val)
  heightMin : Rows s names.heights (fun k (i : Fin (w.length+1)) =>
    minLevel (padded (fun j : Fin w.length => heightAt w j.val)) k i.val) (w.length.log2+1)
  rankMin : Rows s names.minimumRanks (fun k (i : Fin (w.length+1)) =>
    minLevel (padded (fun j : Fin w.length => rankOfStart w j.val)) k i.val) (w.length.log2+1)
def fetchPair (rank : String) : Com := .seq (.assign "rankA" (.get rank (.var "queryI")))
  (.assign "rankB" (.get rank (.var "queryJ")))
def endpoints : Com := .seq (.assign "low" (smaller (.var "rankA") (.var "rankB")))
  (.assign "end" (.add (.var "rankA") (.sub (.var "rankB") (.var "rankA"))))
def lceLookup (names : SuffixNames) : Com := .seq (fetchPair names.ranks)
  (.ite (.eq (.var "rankA") (.var "rankB")) (.assign "minimum" (.sub (.var "length") (.var "queryI")))
    (.seq endpoints (selectMin names.heights)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankRangeMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def optionalMin (bank : String) := Com.ite (.lt (.var "low") (.var "end")) (selectMin bank) (.assign "minimum" (.var "stride"))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankPairLookup
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def requestMin (names : SuffixNames) (a b : String) : Com := .seq (.assign "low" (.var a))
  (.seq (.assign "end" (.var b)) (optionalMin names.minimumRanks))
def pickFirst (names : SuffixNames) := Com.seq (requestMin names "rangeA" "rangeB")
  (.seq (.assign "best" (.get names.starts (.var "minimum"))) (.assign "afterBest" (.add (.var "best") (.lit 1))))
def pickSecond (names : SuffixNames) := Com.seq (requestMin names "rangeA" "best")
  (.seq (.assign "leftMin" (.var "minimum")) (.seq (requestMin names "afterBest" "rangeB")
    (.assign "runner" (.get names.starts (smaller (.var "minimum") (.var "leftMin"))))))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PrimitiveMin
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice prefix_convex)
variable {α : Type} [LinearOrder α]
theorem band_primitive_iff {w : List α} {p : ℕ} (A : AgreementBand w p) (hp : 0< p)
    (room : A.lo+p≤ A.hi) (i : Fin p) :
    Primitive (slice w A.lo p) ↔ ∀ j : Fin p,
      slice w (A.lo+j.val) p=slice w (A.lo+i.val) p → j=i := by
  let root := slice w A.lo p
  have last := (A.agrees (A.lo+p-1) (by omega) (by omega)).1
  have size : root.length=p := by simp [root,slice]; omega
  let x : Fin root.length := ⟨i.val,by rw [size]; exact i.isLt⟩
  have spec := primitive_iff_unique_rotation (u := root) x
  constructor
  · intro prim j eq
    have a := band_rotations A hp room j.val j.isLt
    have b := band_rotations A hp room i.val i.isLt
    let y : Fin root.length := ⟨j.val,by rw [size]; exact j.isLt⟩
    have e := spec.mp prim y (a.symm.trans (eq.trans b))
    exact Fin.ext (congrArg (fun z : Fin root.length => z.val) e)
  · intro unique
    apply spec.mpr
    intro y eq
    let j : Fin p := ⟨y.val,by rw [←size]; exact y.isLt⟩
    have a := band_rotations A hp room j.val j.isLt
    have b := band_rotations A hp room i.val i.isLt
    apply Fin.ext
    exact congrArg (fun z : Fin p => z.val) (unique j (a.trans (eq.trans b.symm)))
/-- The lexicographically least rotation is unique precisely when it
differs in its first p letters from the next least suffix in the interval. -/
theorem primitive_by_second {w : List α} {p : ℕ} (A : AgreementBand w p) (hp : 0< p)
    (room : A.lo+p≤ A.hi) (best second : Fin p) (ne : second≠best)
    (minimum : ∀ j : Fin p, w.drop (A.lo+best.val)≤ w.drop (A.lo+j.val))
    (runner : ∀ j : Fin p, j≠best → w.drop (A.lo+second.val)≤ w.drop (A.lo+j.val)) :
    Primitive (slice w A.lo p) ↔ slice w (A.lo+second.val) p≠slice w (A.lo+best.val) p := by
  rw [band_primitive_iff A hp room best]
  constructor
  · exact fun h eq => ne (h second eq)
  · intro no j same
    by_contra neq
    let b := w.drop (A.lo+best.val)
    let s := w.drop (A.lo+second.val)
    let t := w.drop (A.lo+j.val)
    let common := b.take p
    have f : common <+: b := List.take_prefix ..
    have h : common <+: t := by
      change b.take p <+: t
      change t.take p=b.take p at same
      rw [←same]; exact List.take_prefix ..
    have v : common <+: s := prefix_convex common b s t f h (minimum second) (runner j neq)
    have last := (A.agrees (A.lo+p-1) (by omega) (by omega)).1
    have eq := List.prefix_iff_eq_take.mp v
    have l : common.length=p := by
      have := best.isLt
      simp [common,b]
      omega
    rw [l] at eq
    exact no eq.symm
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SuffixPowerIndex
section
namespace BackreferenceMatching.Repetition
open SubstringIndex
noncomputable section
variable {q : ℕ}
def bandPrimitive (w : Word q) (a p : ℕ) : Bool :=
  if p≤1 then true else
    let best := startAt w (intervalMin (rankOfStart w) a (a+p))
    let next := startAt w (runnerValue (rankOfStart w) a best (a+p))
    decide (rankLCE w best next<p)
private theorem rank_le_suffix (w : Word q) {a b : ℕ} (ha : a≤w.length) (hb : b≤w.length)
    (ordered : rankOfStart w a≤rankOfStart w b) : w.drop a≤w.drop b := by
  have sorted := start_sorted w ordered (rank_fits w b)
  rwa [start_rank w ha,start_rank w hb] at sorted
theorem band_primitive_correct (w : Word q) (p : ℕ) (A : AgreementBand w p) (hp : 0<p)
    (room : A.lo+p≤A.hi) : bandPrimitive w A.lo p=true ↔ Primitive (SubstringIndex.slice w A.lo p) := by
  let a := A.lo
  have tail := (A.agrees (A.lo+p-1) (by omega) (by omega)).1
  have full : a+p+p≤w.length := by dsimp [a]; omega
  by_cases single : p≤1
  · rw [bandPrimitive,if_pos single]
    let i : Fin p := ⟨0,hp⟩
    rw [band_primitive_iff A hp room i]
    exact ⟨fun _ j _ => Fin.ext (by have := j.isLt; change j.val=0; omega),fun _ => rfl⟩
  · let v := rankOfStart w
    let l := intervalMin v a (a+p)
    obtain ⟨best,lb,hb,be⟩ := range_attained v a (a+p) (by omega)
    let s := runnerValue v a best (a+p)
    obtain ⟨next,ln,hn,ne,nx⟩ := runner_attained v a best (a+p) (by omega) lb hb
    let i : Fin p := ⟨best-a,by omega⟩
    let j : Fin p := ⟨next-a,by omega⟩
    have bi : A.lo+i.val=best := by change a+(best-a)=best; omega
    have nj : A.lo+j.val=next := by change a+(next-a)=next; omega
    have different : j≠i := fun eq => ne (nj.symm.trans ((congrArg (fun t : Fin p => A.lo+t.val) eq).trans bi))
    have min_at (k : Fin p) : w.drop (A.lo+i.val)≤w.drop (A.lo+k.val) := by
      rw [bi]; apply rank_le_suffix w (by omega) (by change a+k.val≤_; have := k.isLt; omega)
      change v best≤v (a+k.val)
      rw [be]
      exact (interval_min_spec v (show a<a+p by omega) l).mp (le_refl l) (a+k.val)
        (by omega) (by have := k.isLt; omega)
    have second_at (k : Fin p) (dif : k≠i) : w.drop (A.lo+j.val)≤w.drop (A.lo+k.val) := by
      rw [nj]; apply rank_le_suffix w (by omega) (by change a+k.val≤_; have := k.isLt; omega)
      have neq : a+k.val≠best := fun h => dif (Fin.ext (by change k.val=best-a; omega))
      change v next≤v (a+k.val)
      rw [nx]
      exact (runner_spec v a best (a+p) (by omega) lb hb s).mp (le_refl s)
        (a+k.val) (by omega) (by have := k.isLt; omega) neq
    have prim := primitive_by_second A hp room i j different min_at second_at
    rw [bi,nj] at prim
    have invB : startAt w (intervalMin v a (a+p))=best := by rw [←be]; exact start_rank w (by omega)
    have invN : startAt w (runnerValue v a best (a+p))=next := by rw [←nx]; exact start_rank w (by omega)
    have decode : bandPrimitive w A.lo p=decide (rankLCE w best next<p) := by
      change (if p≤1 then true else _) = _
      simp only [if_neg single]
      change decide (rankLCE w (startAt w (intervalMin v a (a+p)))
        (startAt w (runnerValue v a (startAt w (intervalMin v a (a+p))) (a+p)))<p)=_
      rw [invB,invN]
    rw [decode,decide_eq_true_eq,prim]
    have lc := rank_lce_correct w best next (by omega) (by omega)
    constructor
    · intro lt eq
      have long := lc.2 p ⟨by omega,by omega,eq.symm⟩
      omega
    · intro neSlice
      by_contra! ge
      exact neSlice (lc.1.shorten ge).2.2.symm
/-- All grid probes share these two suffix indexes. Each probe uses a bounded
number of interval minima and suffix-array lookups after preprocessing. -/
def suffixPowerIndex (w : Word q) : PowerIndex w where
  left p b := rankLCE w.reverse (w.length-b) (w.length-(b+p))
  right p b := rankLCE w b (b+p)
  isPrimitive := bandPrimitive w
  left_ok p b fit := left_from_reverse_lce fit (rank_lce_correct _ _ _ (by simp) (by simp))
  right_ok p b fit := right_from_lce (rank_lce_correct _ _ _ (by omega) fit)
  primitive_ok := band_primitive_correct w
end
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.BandTestMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def compareRotations : Com := .ite (.lt (.var "minimum") (.var "period")) (.assign "primitive" (.lit 1)) (.assign "primitive" (.lit 0))
def pairQuery (names : SuffixNames) : Com := .seq (.assign "queryI" (.var "best"))
  (.seq (.assign "queryJ" (.var "runner")) (lceLookup names))
def twoRanks (names : SuffixNames) : Com := .seq (.assign "rangeB" (.add (.var "rangeA") (.var "period")))
  (.seq (pickFirst names) (pickSecond names))
def bandTest (names : SuffixNames) : Com := .ite (.lt (.var "period") (.lit 2)) (.assign "primitive" (.lit 1))
  (.seq (twoRanks names) (.seq (pairQuery names) compareRotations))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridProbeMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Repetition
def coord (rev : Bool) (x : String) : Lax808846Proofs.Imp.Expr :=
  if rev then .sub (.var "length") (.var x) else .var x
def coords (rev : Bool) : Com := .seq (.assign "queryI" (coord rev "anchor")) (.assign "queryJ" (coord rev "shifted"))
def queryGrid (rev : Bool) (names : SuffixNames) := Com.seq (coords rev) (lceLookup names)
def extentsCode (forward backward : SuffixNames) : Com :=
  .seq (queryGrid true backward) (.seq (.assign "rangeA" (.sub (.var "anchor") (.var "minimum")))
    (.seq (queryGrid false forward) (.assign "rangeEnd" (.add (.var "anchor") (.var "minimum")))))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.AlignmentMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def offsetCode : Com :=
  let rest := Lax808846Proofs.Imp.Expr.add (.sub (.sub (.var "rangeEnd") (.var "rangeA")) (.var "period")) (.lit 1)
  .assign "offsetCount" (smaller (.var "period") rest)
def testPrimitive (names : SuffixNames) : Com := .seq (bandTest names)
  (.ite (.eq (.var "primitive") (.lit 1)) offsetCode .skip)
def validBand (names : SuffixNames) : Com :=
  let edge := Lax808846Proofs.Imp.Expr.add (.var "rangeA") (.var "period")
  .ite (.lt (.var "anchor") edge) (.ite (.lt edge (.add (.var "rangeEnd") (.lit 1))) (testPrimitive names) .skip) .skip
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridPlanMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def planSetup : Com := .seq (.assign "offsetCount" (.lit 0)) (.assign "shifted" (.add (.var "anchor") (.var "period")))
def planCode (forward backward : SuffixNames) := Com.seq planSetup
  (.ite (.lt (.var "shifted") (.var "stride")) (.seq (extentsCode forward backward) (validBand forward)) .skip)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordArgumentMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def recordArguments : Com := .seq (.assign "recordStart" (.add (.var "rangeA") (.var "alignment")))
  (.assign "exponent" (.add (.div (.sub (.var "rangeEnd") (.var "recordStart")) (.var "period")) (.lit 1)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordBufferMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def recordCell (s : Env) (i : ℕ) : Option PowerRecord := do
  let a ← (s.arrs "savedStart")[i]?
  let p ← (s.arrs "savedPeriod")[i]?
  let e ← (s.arrs "savedExponent")[i]?
  return ⟨a,p,e⟩
structure RecordBuffer (s : Env) (xs : List PowerRecord) : Prop where
  count : s.vars "numRecords"=xs.length
  cell : ∀ i (r : PowerRecord), xs[i]?=some r → recordCell s i=some r
def storeField (dst src : String) := Com.store dst (.var "numRecords") (.var src)
def saveRecord : Com := .seq (storeField "savedStart" "recordStart") (.seq (storeField "savedPeriod" "period")
  (.seq (storeField "savedExponent" "exponent") (next "numRecords")))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.ComputedTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
def mapBody (kernel : Com) (dst value : String) :=
  Com.seq kernel (.store dst (.var "itemIndex") (.var value))
def computedMap (kernel : Com) (dst limit value : String) := forRange "itemIndex" limit (mapBody kernel dst value)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.AlignmentListMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def emitOne := Com.seq recordArguments saveRecord
def emitAlignments := forRange "alignment" "offsetCount" emitOne
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RenameArrays
section
namespace BackreferenceMatching.ArrayRAM.Rename
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def expr (p : Equiv.Perm String) : Lax808846Proofs.Imp.Expr → Lax808846Proofs.Imp.Expr
  | .lit n => .lit n
  | .var v => .var v
  | .get x i => .get (p x) (expr p i)
  | .bin op l r => .bin op (expr p l) (expr p r)
def cond (p : Equiv.Perm String) : Cond → Cond
  | .eq a b => .eq (expr p a) (expr p b)
  | .lt a b => .lt (expr p a) (expr p b)
def code (p : Equiv.Perm String) : Com → Com
  | .assign x e => .assign x (expr p e)
  | .store x i e => .store (p x) (expr p i) (expr p e)
  | .seq c d => .seq (code p c) (code p d)
  | .ite b c d => .ite (cond p b) (code p c) (code p d)
  | .while b c => .while (cond p b) (code p c)
  | .skip => .skip
  | .read x => .read x
  | .write e => .write (expr p e)
variable (p : Equiv.Perm String)
end BackreferenceMatching.ArrayRAM.Rename
end

-- BackreferenceMatching.DoublingKeys
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def setSentinel : Com := .store "numbered" (.var "length") (.lit 0)
def clippedOffset : Lax808846Proofs.Imp.Expr :=
  .sub (.var "length") (.sub (.var "length") (.add (.var "index") (.var "span")))
def fillLow := tabulate "low" (.var "index") (.get "numbered" clippedOffset)
def fillPacked := tabulate "packed" (.var "index") (.add (.mul (.get "high" (.var "index")) (.var "radix"))
  (.get "low" (.var "index")))
def keyCode : Com := .seq setSentinel (.seq (copyRange "numbered" "high") (.seq fillLow fillPacked))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPass
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def clearBody : Com := .store "hist" (.var "index") (.lit 0)
def clearCode := forRange "index" "radix" clearBody
def stablePass : Com := .seq clearCode (.seq countCode (.seq offsetsCode placeCode))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPairMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
noncomputable section
def idPayload := tabulate "payload" (.var "index") (.var "index")
def gatherHigh := tabulate "tag" (.var "index") (.get "high" (.get "sorted" (.var "index")))
def sortPairs : Com := .seq (copyRange "low" "tag") (.seq idPayload
  (.seq stablePass (.seq gatherHigh (.seq (copyRange "sorted" "payload") stablePass))))
end
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankLabelMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def chosenName : Com := .ite (.eq (.var "token") (.var "lastKey")) .skip
  (.assign "name" (.add (.var "index") (.lit 1)))
def labelBody : Com :=
  .seq (.assign "token" (.get "packed" (.get "sorted" (.var "index"))))
    (.seq chosenName (.seq (.store "numbered" (.get "sorted" (.var "index")) (.var "name"))
      (.assign "lastKey" (.var "token"))))
def labelCode : Com := .seq (.assign "lastKey" (.lit 0)) (.seq (.assign "name" (.lit 1)) (forRange "index" "length" labelBody))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixRankMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def doubleRow : Com := .seq keyCode (.seq sortPairs labelCode)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankHistory
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def archiveRow := tabulate "history" (.add (.var "rowStart") (.var "index")) (.get "numbered" (.var "index"))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.DoublingMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def moveRow := Com.assign "rowStart" (.add (.var "rowStart") (.var "length"))
def growSpan := Com.assign "span" (.add (.var "span") (.var "span"))
def levelBody := Com.seq doubleRow (.seq moveRow (.seq archiveRow growSpan))
def buildLevels := forRange "level" "rounds" levelBody
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixInitialization
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def firstRow := tabulate "numbered" (.var "index") (.add (.get "letters" (.var "index")) (.lit 1))
def rankSetup (q : ℕ) : Com :=
  .seq (.assign "radix" (.add (.var "length") (.lit (q+1))))
    (.seq (.assign "rounds" (.add (.get "logs" (.var "length")) (.lit 1)))
      (.seq (.assign "span" (.lit 1)) (.assign "rowStart" (.lit 0))))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEComparison
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def nameAt (key : String) : Lax808846Proofs.Imp.Expr :=
  .get "history" (.add (.mul (.var "probeLevel") (.var "length")) (.var key))
def takeIfEqual : Com := .ite (.eq (nameAt "posI") (nameAt "posJ"))
  (.assign "extent" (.add (.var "extent") (.var "block"))) .skip
def compareBlock : Com :=
  .ite (.lt (.var "length") (.add (.var "posI") (.var "block"))) .skip
    (.ite (.lt (.var "length") (.add (.var "posJ") (.var "block"))) .skip takeIfEqual)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEIteration
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def prepareLevel := Com.seq (.assign "probeLevel" (.sub (.sub (.var "rounds") (.lit 1)) (.var "probe")))
  (.seq (.assign "block" (.get "powers" (.var "probeLevel")))
    (.seq (.assign "posI" (.add (.var "queryI") (.var "extent"))) (.assign "posJ" (.add (.var "queryJ") (.var "extent")))))
def extendBody := Com.seq prepareLevel compareBlock
def extendCode := Com.seq (.assign "extent" (.lit 0)) (forRange "probe" "rounds" extendBody)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPermutationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def invertRanks := tabulate "starts" (.get "numbered" (.var "index")) (.var "index")
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.HeightMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def readAdjacent : Com := .seq (.assign "queryI" (.get "starts" (.var "index")))
  (.assign "queryJ" (.get "starts" (.add (.var "index") (.lit 1))))
def heightBody : Com := .seq readAdjacent (.seq extendCode (.store "heights" (.var "index") (.var "extent")))
def heightCode := forRange "index" "length" heightBody
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPreprocessing
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def buildRankTable (q : ℕ) := Com.seq (rankSetup q) (.seq (.seq firstRow archiveRow) buildLevels)
def invertAll := Com.seq setSentinel (.seq (.assign "length" (.add (.var "length") (.lit 1)))
  (.seq invertRanks (.assign "length" (.sub (.var "length") (.lit 1)))))
def suffixCode (q : ℕ) := Com.seq (buildRankTable q) (.seq invertAll heightCode)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.IndexSentinel
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def prepareRMQ : Com := .seq (.assign "lastPos" (.var "length"))
  (.seq (.store "heights" (.var "length") (.lit 0)) (.seq (.assign "length" (.add (.var "length") (.lit 1)))
    (.assign "stride" (.var "length"))))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def rmqBody (bank : String) := Com.seq (computeMinRow bank)
  (.seq moveRow (.seq (copyRow "minScratch" bank) growSpan))
def rmqLevels (bank : String) := forRange "level" "rounds" (rmqBody bank)
def rmqCode (src bank : String) := Com.seq (.assign "rowStart" (.lit 0))
  (.seq (.assign "span" (.lit 1)) (.seq (copyRow src bank) (rmqLevels bank)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixIndexMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def nativeNames : SuffixNames := ⟨"numbered","starts","heightMin","rankMin"⟩
def suffixMinima : Com := .seq prepareRMQ
  (.seq (rmqCode "heights" "heightMin")
    (.seq (rmqCode "numbered" "rankMin") (.assign "length" (.var "lastPos"))))
def buildSuffixIndex (q : ℕ) := Com.seq (suffixCode q) suffixMinima
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.DualSuffixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def mirrorBank : Equiv.Perm String :=
  let text := Equiv.swap "letters" "mirrorLetters"
  let ranks := text.trans (Equiv.swap "numbered" "mirrorRanks")
  let order := ranks.trans (Equiv.swap "starts" "mirrorStarts")
  (order.trans (Equiv.swap "rankMin" "mirrorRankMin")).trans (Equiv.swap "heightMin" "mirrorHeightMin")
def mirrorNames : SuffixNames := ⟨"mirrorRanks","mirrorStarts","mirrorHeightMin","mirrorRankMin"⟩
def reflectLetters := tabulate "mirrorLetters" (.var "index")
  (.get "letters" (.sub (.sub (.var "length") (.lit 1)) (.var "index")))
def dualIndex (q : ℕ) := Com.seq (buildSuffixIndex q) (.seq reflectLetters (Rename.code mirrorBank (buildSuffixIndex q)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridProducer
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def anchorCode := Com.assign "anchor" (.mul (.var "gridIndex") (.var "period"))
def gridItem := Com.seq anchorCode (.seq (planCode nativeNames mirrorNames) emitAlignments)
def periodLoop := forRange "gridIndex" "probeCount" gridItem
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridEnumerationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def periodSetup : Com := .seq (.assign "period" (.add (.var "periodIndex") (.lit 1)))
  (.assign "probeCount" (.add (.div (.var "length") (.var "period")) (.lit 1)))
def periodItem := Com.seq periodSetup periodLoop
def gridLoop := forRange "periodIndex" "length" periodItem
def enumerateCode := Com.seq (.assign "numRecords" (.lit 0)) gridLoop
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianBoundaries
section
namespace BackreferenceMatching.SubstringIndex
def heightKey (v : ℕ → ℕ) (n i : ℕ) := v i*(n+1)+i
def leftAllowed (keys : ℕ → ℕ) (k t : ℕ) : Prop :=
  t ≤ k ∧ ∀ i,k-t ≤ i → i < k → keys k ≤ keys i
def rightAllowed (keys : ℕ → ℕ) (n k t : ℕ) : Prop :=
  k+1+t ≤ n ∧ ∀ i,k < i → i < k+1+t → keys k ≤ keys i
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianGeometry
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
def leftReach (v : ℕ → ℕ) (n k : ℕ) := by
  classical
  exact Nat.findGreatest (leftAllowed (heightKey v n) k) k
def rightReach (v : ℕ → ℕ) (n k : ℕ) := by
  classical
  exact Nat.findGreatest (rightAllowed (heightKey v n) n k) n
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SearchBoundaryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def halveStride := Com.assign "searchStride" (.bin .div (.var "searchStride") (.lit 2))
def makeProbe := Com.assign "probeLength" (.add (.var "searchBest") (.var "searchStride"))
def commitProbe := Com.ite (.lt (.lit 0) (.var "probeOk")) (.assign "searchBest" (.var "probeLength")) .skip
def searchBody (test : Com) := Com.seq halveStride (.seq makeProbe (.seq test commitProbe))
def boundaryCode (test : Com) := Com.seq (.assign "searchBest" (.lit 0))
  (.seq (.assign "searchStride" (.var "initialStride")) (forRange "searchStep" "searchRounds" (searchBody test)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianRangeChecks
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def boundaryEnds (right : Bool) : Com :=
  if right then .seq (.assign "low" (.var "boundaryBase")) (.assign "end" (.add (.var "boundaryBase") (.var "probeLength")))
  else .seq (.assign "low" (.sub (.var "boundaryBase") (.var "probeLength"))) (.assign "end" (.var "boundaryBase"))
def probeBit (n : ℕ) := Com.assign "probeOk" (.lit n)
def goodMinimum := Com.ite (.lt (.var "minimum") (.var "threshold")) (probeBit 0) (probeBit 1)
def realRangeTest (names : SuffixNames) (right : Bool) := Com.seq (boundaryEnds right) (.seq (selectMin names.heights) goodMinimum)
def rangePredicate (names : SuffixNames) (right : Bool) := Com.ite (.lt (.var "available") (.var "probeLength")) (probeBit 0)
  (.ite (.eq (.var "probeLength") (.lit 0)) (probeBit 1) (realRangeTest names right))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def boundarySetup (right : Bool) :=
  if right then Com.seq (.assign "boundaryBase" (.add (.var "cut") (.lit 1)))
    (.seq (.assign "available" (.sub (.var "length") (.var "boundaryBase"))) (.assign "threshold" (.var "cutHeight")))
  else Com.seq (.assign "boundaryBase" (.var "cut"))
    (.seq (.assign "available" (.var "cut")) (.assign "threshold" (.add (.var "cutHeight") (.lit 1))))
def scanSide (names : SuffixNames) (right : Bool) := Com.seq (boundarySetup right) (boundaryCode (rangePredicate names right))
def cutSideTime (n : ℕ) := 10+(72*(n.log2+1)+10)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def readCut (names : SuffixNames) := Com.seq (.assign "cut" (.var "itemIndex"))
  (.assign "cutHeight" (.get names.heights (.var "itemIndex")))
def reachKernel (names : SuffixNames) (right : Bool) := Com.seq (readCut names) (scanSide names right)
def reachAll (names : SuffixNames) (right : Bool) (dst : String) := computedMap (reachKernel names right) dst "length" "searchBest"
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CutRowAccess
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Repetition.IndexRAM
variable {q : ℕ}
structure CutTables (s : Env) (w : Word q) : Prop where
  order : Window s "cutStarts" (w.length+1) (fun i => startAt w i.val)
  heights : Window s "cutHeights" w.length (fun i => heightAt w i.val)
  left : Window s "cutLeft" w.length (fun k => leftReach (heightAt w) w.length k.val)
  right : Window s "cutRight" w.length (fun k => rightReach (heightAt w) w.length k.val)
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.VariableAlphabetIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
/-- Substituting a register for the alphabet constant changes only the
first arithmetic instruction in the suffix-index builder. -/
def runtimeSetup : Com :=
  .seq (.assign "radix" (.add (.var "length") (.var "alphabetPlusOne")))
    (.seq (.assign "rounds" (.add (.get "logs" (.var "length")) (.lit 1)))
      (.seq (.assign "span" (.lit 1)) (.assign "rowStart" (.lit 0))))
def runtimeIndex : Com :=
  .seq (.seq (.seq runtimeSetup (.seq (.seq firstRow archiveRow) buildLevels)) (.seq invertAll heightCode)) suffixMinima
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PowersTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def powerBody := Com.seq (.store "powers" (.var "index") (.var "powValue"))
  (.assign "powValue" (.add (.var "powValue") (.var "powValue")))
def powerCode := Com.seq (.assign "powValue" (.lit 1)) (forRange "index" "powerCount" powerBody)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.TextIndexTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Automata.MatrixRAM
def prepTextTables : Com :=
  .seq (.assign "textSize" (.var "length"))
    (.seq (.assign "logCount" (.mul (.lit 2) (.add (.var "length") (.lit 1))))
      (.seq logCode (.seq (.assign "powerCount" (.add (.get "logs" (.var "length")) (.lit 1))) powerCode)))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RuntimeTextIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM Automata.MatrixRAM
def indexSpace (q n : ℕ) := (n.log2+1+1)*(n+1)+2*(n+1)+(q+n+1)+3
def indexCost (q n : ℕ) := 60*(n+1)+30+700*(q+n+2)*(n.log2+2)
structure IndexLimits (B q n : ℕ) : Prop where
  words : 2*(n+1)+1 < B
  keys : q+n+1 < B
  pairs : (q+n+1)*(q+n+1) < B
  rows : (n.log2+1+1)*(n+1) < B
  jump : n+2^(n.log2+1) < B
def prepareIndex := Com.seq prepTextTables runtimeIndex
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CutIndexBuild
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine Repetition.IndexRAM
variable {q : ℕ}
def cutSeed := Com.seq (.assign "searchRounds" (.add (.get "logs" (.var "length")) (.lit 1)))
  (.assign "initialStride" (.shiftl (.lit 1) (.var "searchRounds")))
def takeCutSnapshot := Com.seq (copyRange "heightMin" "cutHeights") (.seq (.assign "length" (.var "stride")) (copyRange "starts" "cutStarts"))
def makeCuts := Com.seq cutSeed (.seq (reachAll nativeNames false "cutLeft") (.seq (reachAll nativeNames true "cutRight") takeCutSnapshot))
def cutIndexTime (n : ℕ) := 2*((5+cutSideTime n+11)*n+6)+24*(n+1)+23
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.JobTextSource
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
structure TextSource (s : Env) (w : Word q) : Prop where
  length : s.vars "originalLength"=w.length
  forward : Window s "sourceLetters" w.length (fun i => w[i.val].val)
  backward : Window s "sourceReverse" w.reverse.length (fun i => w.reverse[i.val].val)
def sourceName (back : Bool) := if back then "sourceReverse" else "sourceLetters"
def orientText (back : Bool) := Com.seq (.assign "length" (.var "originalLength")) (.seq (.assign "textSize" (.var "originalLength"))
  (.seq (copyRange (sourceName back) "letters") (copyRange "letters" "gapText")))
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.GridPreparation
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Automata.MatrixRAM
open BackreferenceMatching.Repetition
structure GridLimits (B C q n : ℕ) : Prop where
  doubled : 2*(n+1)+1 < B
  radix : q+n+1 < B
  radix2 : (q+n+1)*(q+n+1) < B
  rows : (n.log2+1+1)*(n+1) < B
  jump : n+2^(n.log2+1) < B
  count : 4*(n+1)*(n.log2+1) < B
  radixSpace : q+n+1 ≤ C
  rowSpace : (n.log2+1+1)*(n+1) ≤ C
  logSpace : 2*(n+1) ≤ C
  records : 4*(n+1)*(n.log2+1) ≤ C
def gridPreparation (q : ℕ) := Com.seq prepTextTables (.seq (dualIndex q) enumerateCode)
def gridTime (q n : ℕ) := (60*(n+1)+30)+(1420*(q+n+2)*(n.log2+2))+600*(n+1)*(n.log2+2)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.BranchTextTables
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
structure BaseText (s : Env) (w : Word q) : Prop where
  source : TextSource s w
  cuts : CutTables s w
  repetitions : RecordBuffer s (records (suffixPowerIndex w))
structure OriginalSuffix (s : Env) (w : Word q) : Prop where
  index : SuffixTables s w nativeNames
  logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2)
  powers : Window s "powers" (w.length.log2+1) (fun i => 2^i.val)
def prepareBase (q : ℕ) := Com.seq (gridPreparation q) (.seq (orientText false)
  (.seq (.assign "alphabetPlusOne" (.lit (q+1))) (.seq prepareIndex makeCuts)))
def baseTime (q n : ℕ) := gridTime q n+(24*n+16)+2+indexCost q n+cutIndexTime n
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

end


