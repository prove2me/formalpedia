-- Prove2me | solution 1 for ssc_d1_query_copy
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:50.589965+00:00
-- url     : https://prove2.me/submissions/ada8f442-2c05-4978-a628-1ba3b9580109

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_5a.hex_eb.Thm_ssc_tm_copy_input
namespace QueryCopyProof
open Ssc Ssc.D1

private theorem cleanUnary (n : ℕ) : Symbol.blank∉unary n := by simp [unary]
private theorem cleanBits (l : List Bool) : Symbol.blank∉l.map bit := by
  intro h
  obtain ⟨b,_,hb⟩ := List.mem_map.mp h
  cases b <;> simp [bit] at hb

private theorem cleanConcat {α : Type} (l : List α) (f : α → List Symbol)
    (clean : ∀ i, Symbol.blank∉f i) : Symbol.blank∉l.flatMap f := by
  intro h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  exact clean i hi

private theorem cleanVertex {e : ℕ} (port : List (Fin e)) (desc : List Bool) :
    Symbol.blank∉encodeTensorVertex port desc := by
  simp [encodeTensorVertex,cleanUnary,cleanConcat port (fun j => unary j.val) (fun j => cleanUnary j.val),cleanBits]

private theorem cleanNetwork (I : Input) : Symbol.blank∉encode I := by
  simp [encode,encodePortNetwork,cleanUnary,cleanConcat _ _ (fun i => cleanVertex (I.leftPort i) (I.leftDescription i)),
    cleanConcat _ _ (fun i => cleanVertex (I.rightPort i) (I.rightDescription i))]

private theorem clean (I : Input) (v : Vertex I) (args : List Bool) : Symbol.blank∉query I v args := by
  cases v <;> simp [query,cleanNetwork,cleanUnary,cleanBits]

private theorem piece {α β : Type} (l : List α) (f : α → List β) (i : α) (inside : i∈l) :
    (f i).length≤(l.flatMap f).length := by
  induction l with
  | nil => simp at inside
  | cons a l ih =>
    rcases List.mem_cons.mp inside with e | h
    · subst a; simp
    · simp only [List.flatMap_cons,List.length_append]; exact Nat.le_add_left_of_le (ih h)

private theorem portLen {e : ℕ} (xs : List (Fin e)) (desc : List Bool) :
    xs.length≤(encodeTensorVertex xs desc).length := by
  simp [encodeTensorVertex,unary]

private theorem size (I : Input) (v : Vertex I) (args : List Bool)
    (arity : args.length=(ports I v).length) : (query I v args).length≤3*(encode I).length+2 := by
  cases v with
  | inl i =>
    let f := fun j => encodeTensorVertex (I.leftPort j) (I.leftDescription j)
    have h := le_trans (portLen (I.leftPort i) (I.leftDescription i))
      (piece (List.finRange I.left) f i (List.mem_finRange i))
    dsimp [f] at h
    change args.length=(I.leftPort i).length at arity
    have idx := i.isLt
    simp only [query,encode,encodePortNetwork,List.length_append,List.length_map,List.length_cons,List.length_nil,
      unary,List.length_replicate]
    omega
  | inr i =>
    let f := fun j => encodeTensorVertex (I.rightPort j) (I.rightDescription j)
    have h := le_trans (portLen (I.rightPort i) (I.rightDescription i))
      (piece (List.finRange I.right) f i (List.mem_finRange i))
    dsimp [f] at h
    change args.length=(I.rightPort i).length at arity
    have idx := i.isLt
    simp only [query,encode,encodePortNetwork,List.length_append,List.length_map,List.length_cons,List.length_nil,
      unary,List.length_replicate]
    omega

end QueryCopyProof

theorem solution (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let m := (Ssc.D1.encode I).length
    let t := n*(2*n+6)+1
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse) word (n+1)
    n≤3*m+2 ∧ t≤(3*m+2)*(6*m+10)+1 ∧ Ssc.after Ssc.copyMachine word t=some done ∧
      Turing.TM0.step Ssc.copyMachine done.1=none ∧
      ∀ j ≤ t, ∀ c pos, Ssc.after Ssc.copyMachine word j=some (c,pos) → 0≤pos ∧ pos≤6*(m:ℤ)+5 := by
  dsimp only
  have h := QueryCopyProof.size I v args arity
  have ⟨after,stop,cells⟩ := ssc_tm_copy_input (Ssc.D1.query I v args) (QueryCopyProof.clean I v args)
  refine ⟨h,Nat.add_le_add_right (Nat.mul_le_mul h (by omega)) 1,after,stop,?_⟩
  intro j hj c pos hpos
  obtain ⟨low,high⟩ := cells j hj c pos hpos
  exact ⟨low,by omega⟩
