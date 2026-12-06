-- Prove2me | Definitions.hex_26.hex_95.Def_SscBoundedIndex
-- name    : SscBoundedIndex
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:42.295683+00:00
-- url     : https://prove2.me/theorems/2695e64c-c160-5d87-9b5c-bdb2e56d9b77
-- title:
--   Reading a binary mode index within a unary cap
-- statement:
--   A reverse digit scan computes a bounded unary index with a fixed program.

import Definitions.hex_1f.hex_14.Def_SscParsingPrimitives

namespace Ssc.WordCode.BoundedIndex

open Block Resources

def field : Fin 5 ↪ Fin 8 := ⟨![2,1,4,5,6],by decide⟩
def reader : Fin 3 ↪ Fin 8 := ⟨![4,2,7],by decide⟩
def twice : Block 8 := seq (append 2 2) (WordArithmetic.select 3 (fun b=>if b then push 2 true else skip))
def crop := Allocation.place field WordChunk.program
def parse_ := Allocation.place reader PackedNat.program
def body : Block 8 := series [twice,crop,parse_,Block.tail 3]
def loop : Block 8 := times 0 body
def init : Block 8 := series [clear 3,moveRev 0 3,assign 0 3,clear 2]
def program : Block 8 := seq init loop

def next (cap value : ℕ) (b : Bool) := min cap (2*value+(if b then 1 else 0))

theorem clip (w n : ℕ) : (PackedNat.split (WordChunk.padded w (List.replicate n true))).1=min w n := by
  induction w generalizing n with
  | zero => simp [WordChunk.padded,PackedNat.split]
  | succ w ih =>
    cases n with
    | zero => simp [WordChunk.padded,PackedNat.split]
    | succ n => simp [WordChunk.padded,List.replicate_succ,PackedNat.split,ih,Nat.succ_min_succ]

theorem doubled (s : Store 8) (b : Bool) (bs : List Bool) (input : s 3=b::bs) :
    twice.proc.result s 2=(if b then [true] else [])++(s 2++s 2) := by
  let a := (append (2:Fin 8) 2).proc.result s
  have h : a 3=b::bs := by simpa (disch := decide) [a,append,Function.update_of_ne] using input
  have eq := WordArithmetic.selectRun (3:Fin 8) (fun b=>if b then push 2 true else skip) a b bs h
  change twice.proc.result s=(if b then push 2 true else skip).proc.result a at eq
  rw [eq]; cases b <;> simp [a,append,skip,push]

private theorem cropped (a : Store 8) :
    crop.proc.result a 4=WordChunk.padded (a 1).length (a 2) ∧ crop.proc.result a 5=[] ∧ crop.proc.result a 6=[] := by
  have at_ (j : Fin 5) : crop.proc.result a (field j)=WordChunk.program.proc.result (a ∘ field) j := Allocation.atPort _ _ _ _
  have ⟨o,_,r,c,_⟩ := WordChunk.run (a ∘ field)
  exact ⟨(at_ 2).trans o,(at_ 3).trans r,(at_ 4).trans c⟩

private theorem parsed (a : Store 8) :
    parse_.proc.result a 4=(PackedNat.split (a 4)).2 ∧
      parse_.proc.result a 2=List.replicate (PackedNat.split (a 4)).1 true ∧ parse_.proc.result a 7=[] := by
  have at_ (j : Fin 3) : parse_.proc.result a (reader j)=PackedNat.program.proc.result (a ∘ reader) j := Allocation.atPort _ _ _ _
  have ⟨o,r,c⟩ := PackedNat.run (a ∘ reader)
  exact ⟨(at_ 0).trans o,(at_ 1).trans r,(at_ 2).trans c⟩

theorem bodyFacts (s : Store 8) :
    let t := body.proc.result s
    let a := twice.proc.result s
    let xs := WordChunk.padded (s 1).length (a 2)
    t 0=s 0 ∧ t 1=s 1 ∧ t 2=List.replicate (PackedNat.split xs).1 true ∧ t 3=(s 3).tail ∧
      t 4=(PackedNat.split xs).2 ∧ t 5=[] ∧ t 6=[] ∧ t 7=[] := by
  let a := twice.proc.result s
  let b := crop.proc.result a
  let c := parse_.proc.result b
  have a1 : a 1=s 1 := twice.frame 1 (by decide) s
  have ⟨x,r,cnt⟩ := cropped a
  have ⟨rem_,number,empty⟩ := parsed b
  change b 4=WordChunk.padded (a 1).length (a 2) at x
  rw [a1] at x
  have c5 : c 5=[] := (parse_.frame 5 (by decide) b).trans r
  have c6 : c 6=[] := (parse_.frame 6 (by decide) b).trans cnt
  have c3 : c 3=s 3 := (parse_.frame 3 (by decide) b).trans ((crop.frame 3 (by decide) a).trans (twice.frame 3 (by decide) s))
  refine ⟨body.frame 0 (by decide) s,body.frame 1 (by decide) s,?_,?_,?_,?_,?_,?_⟩
  · exact ((Block.tail (3:Fin 8)).frame 2 (by decide) c).trans (number.trans (by rw [x]))
  · change (c 3).tail=(s 3).tail; rw [c3]
  · exact ((Block.tail (3:Fin 8)).frame 4 (by decide) c).trans (rem_.trans (by rw [x]))
  · exact ((Block.tail (3:Fin 8)).frame 5 (by decide) c).trans c5
  · exact ((Block.tail (3:Fin 8)).frame 6 (by decide) c).trans c6
  · exact ((Block.tail (3:Fin 8)).frame 7 (by decide) c).trans empty

theorem bodyStable : Stable body := by
  intro n s hn fit i
  obtain ⟨a,b,c,d,e,f,g,h⟩ := bodyFacts s
  have v := PackedNat.size (WordChunk.padded (s 1).length (twice.proc.result s 2))
  simp only [WordChunk.length] at v
  fin_cases i
  · simpa [a] using fit 0
  · simpa [b] using fit 1
  · change (body.proc.result s 2).length≤n+0; rw [c,List.length_replicate]; exact v.1.trans (fit 1)
  · change (body.proc.result s 3).length≤n+0; rw [d,List.length_tail]; have := fit 3; omega
  · change (body.proc.result s 4).length≤n+0; rw [e]; exact v.2.trans (fit 1)
  · simp [f]
  · simp [g]
  · simp [h]

theorem polynomial : Poly program := by
  have dup : Poly twice := poly_seq (append_poly _ _) (WordArithmetic.selectPoly _ _ (fun b=>by
    cases b
    · exact poly_skip
    · exact push_poly _ _))
  have check : Poly body := poly_seq dup (poly_seq (Allocation.polynomial field WordChunk.polynomial)
    (poly_seq (Allocation.polynomial reader PackedNat.polynomial) (poly_seq (tail_poly _) poly_skip)))
  have setup : Poly init := poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) (poly_seq (assign_poly _ _)
    (poly_seq (clear_poly _) poly_skip)))
  exact poly_seq setup (times_poly 0 body (by decide) check bodyStable)

theorem stable : Stable program := by
  have start : Stable init := growth_seq (reverse_stable (0:Fin 8) 3 (by decide)) (growth_seq (assign_stable (0:Fin 8) 3)
    (growth_seq (clear_stable _) stable_skip))
  exact growth_seq start (times_stable 0 body (by decide) bodyStable)

end Ssc.WordCode.BoundedIndex


