-- Prove2me | Definitions.hex_b7.hex_78.Def_SscWordVisit
-- name    : SscWordVisit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:11.507405+00:00
-- url     : https://prove2.me/theorems/b778a89b-d9b4-5abe-900f-759b6c59d37c
-- title:
--   Enumeration in increasing binary order
-- statement:
--   The counter is composed with an actual callback. All words of the specified width occur in increasing numerical order, and the final state agrees with folding the callback.

import Definitions.hex_3d.hex_eb.Def_SscWordCounter
import Definitions.hex_d8.hex_67.Def_SscWordAllocation
import Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram

namespace Ssc.WordCode.WordVisit

open Block Resources

abbrev Slots (v : ℕ) := Fin 4 ↪ Fin v

def round {v} (e : Slots v) (body : Block v) := seq body (Allocation.place e WordCounter.program)

theorem polynomial {v} (e : Slots v) {body : Block v} (p : Poly body) : Poly (round e body) :=
  poly_seq p (Allocation.polynomial e WordCounter.polynomial)

theorem stable {v} (e : Slots v) {body : Block v} (p : Stable body) : Stable (round e body) :=
  growth_seq p (Allocation.growth e WordCounter.stable)

theorem progress {v} (e : Slots v) (body : Block v) (s : Store v)
    (keep : body.proc.result s (e 0)=s (e 0)) :
    let x := s (e 0)
    let t := (round e body).proc.result s
    (t (e 0)).length=x.length ∧
    (if bitsValue x+1=2^x.length then t (e 3)=[] ∧ bitsValue (t (e 0))=0
     else t (e 3)=[true] ∧ bitsValue (t (e 0))=bitsValue x+1) := by
  dsimp only
  let a := body.proc.result s
  let x := s (e 0)
  let z := WordCounter.scan true x
  let t := (round e body).proc.result s
  have inside (j : Fin 4) : t (e j)=WordCounter.program.proc.result (a ∘ e) j :=
    Allocation.atPort e a _ j
  have eq : (a ∘ e) 0=x := keep
  obtain ⟨num,_,_,flag⟩ := WordCounter.run (a ∘ e)
  rw [eq] at num flag
  have nword : t (e 0)=z.1 := (inside 0).trans num
  have gword : t (e 3)=WordCounter.gate z.2 := (inside 3).trans flag
  have len : z.1.length=x.length := WordCounter.width true x
  have bound := WordCounter.below x
  have smaller := WordCounter.below z.1
  rw [len] at smaller
  have val : bitsValue z.1+2^x.length*(if z.2 then 1 else 0)=bitsValue x+1 := WordCounter.value true x
  change (t (e 0)).length=x.length ∧ _
  refine ⟨nword ▸ len,?_⟩
  change if bitsValue x+1=2^x.length then t (e 3)=[] ∧ bitsValue (t (e 0))=0
         else t (e 3)=[true] ∧ bitsValue (t (e 0))=bitsValue x+1
  rw [nword,gword]
  cases carry : z.2 with
  | false =>
    simp [carry] at val
    rw [if_neg (by omega)]
    exact ⟨rfl,val⟩
  | true =>
    simp [carry] at val
    rw [if_pos (by omega)]
    exact ⟨rfl,by omega⟩

def states {v} (p : Block v) (s : Store v) : ℕ→Store v
  | 0 => s
  | n+1 => p.proc.result (states p s n)

theorem sizes {v} (p : Block v) (safe : Stable p) {s : Store v} {B} (b : 2≤B) (fits : Fits s B) :
    ∀ i, Fits (states p s i) B := by
  intro i
  induction i with
  | zero => exact fits
  | succ i ih => exact safe B _ b ih

theorem order {v w} (e : Slots v) (body : Block v) (s : Store v)
    (keep : ∀ t,body.proc.result t (e 0)=t (e 0))
    (zero : bitsValue (s (e 0))=0) (width : (s (e 0)).length=w) :
    ∀ j, j<2^w → let x := states (round e body) s j (e 0)
    x.length=w ∧ bitsValue x=j := by
  intro j
  induction j with
  | zero => exact fun _=>⟨width,zero⟩
  | succ j ih =>
    intro inside
    obtain ⟨len,rank⟩ := ih (by omega)
    let t := states (round e body) s j
    have ⟨same,next⟩ := progress e body t (keep t)
    change (t (e 0)).length=w at len
    change bitsValue (t (e 0))=j at rank
    rw [rank,len,if_neg (by omega)] at next
    exact ⟨same.trans len,next.2⟩

theorem schedule {v w B H} (e : Slots v) (body : Block v) (s : Store v)
    (keep : ∀ t,body.proc.result t (e 0)=t (e 0))
    (zero : bitsValue (s (e 0))=0) (width : (s (e 0)).length=w)
    (room : ∀ i, i<2^w → Fits (states (round e body) s i) B)
    (cost : ∀ i, i<2^w → (round e body).proc.bound (states (round e body) s i)≤H) :
    Rounds (round e body).proc (e 3) B H s (2^w) (states (round e body) s (2^w)) := by
  let p := round e body
  let atIndex := states p s
  have each (rem j : ℕ) (eq : j+rem+1=2^w) :
      Rounds p.proc (e 3) B H (atIndex j) (rem+1) (atIndex (2^w)) := by
    induction rem generalizing j with
    | zero =>
      have inside : j<2^w := by omega
      obtain ⟨len,rank⟩ := order e body s keep zero width j inside
      have gr := (progress e body (atIndex j) (keep _)).2
      change (atIndex j (e 0)).length=w at len
      change bitsValue (atIndex j (e 0))=j at rank
      rw [rank,len,if_pos (by omega)] at gr
      have end_ : atIndex (2^w)=p.proc.result (atIndex j) := by
        rw [show 2^w=j+1 by omega]; rfl
      rw [end_]
      exact .finish (room j inside) (cost j inside) gr.1
    | succ rem ih =>
      have inside : j<2^w := by omega
      obtain ⟨len,rank⟩ := order e body s keep zero width j inside
      have gr := (progress e body (atIndex j) (keep _)).2
      change (atIndex j (e 0)).length=w at len
      change bitsValue (atIndex j (e 0))=j at rank
      rw [rank,len,if_neg (by omega)] at gr
      exact .more (room j inside) (cost j inside) (by rw [show p.proc.result (atIndex j) (e 3)=[true] from gr.1]; decide)
        (ih (j+1) (by omega))
  have positive := Nat.two_pow_pos w
  obtain ⟨rem,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have out := each rem 0 (by omega)
  have count : rem+1=2^w := by omega
  rw [count] at out
  exact out

/-- The value computed during iteration agrees with folding the callback in increasing
binary order. The list used to state the result is never allocated by the program. -/
theorem foldResult {v} {A : Type} (p : Block v) (s : Store v) (read : Store v→A)
    (f : A→ℕ→A) (m : ℕ)
    (one : ∀ i<m,read (p.proc.result (states p s i))=f (read (states p s i)) i) :
    read (states p s m)=(List.range m).foldl f (read s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.foldl_append]
    change read (p.proc.result (states p s m))=f _ m
    rw [one m (by omega),ih (fun i hi=>one i (by omega))]

end Ssc.WordCode.WordVisit


