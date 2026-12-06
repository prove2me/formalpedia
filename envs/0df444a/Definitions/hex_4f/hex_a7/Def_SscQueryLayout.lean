-- Prove2me | Definitions.hex_4f.hex_a7.Def_SscQueryLayout
-- name    : SscQueryLayout
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.81486+00:00
-- url     : https://prove2.me/theorems/4fa7776b-52bc-5b92-bc59-933ec7c3072c
-- title:
--   Size and alphabet of a vertex query
-- statement:
--   The external entry query is blank-free and has at most three times the encoded network length plus two symbols when its arity is correct.

import Definitions.hex_b7.hex_c1.Def_SscContraction
namespace Ssc.D1.QueryLayout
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

theorem cleanNetwork (I : Input) : Symbol.blank∉encode I := by
  simp [encode,encodePortNetwork,cleanUnary,cleanConcat _ _ (fun i => cleanVertex (I.leftPort i) (I.leftDescription i)),
    cleanConcat _ _ (fun i => cleanVertex (I.rightPort i) (I.rightDescription i))]

theorem clean (I : Input) (v : Vertex I) (args : List Bool) : Symbol.blank∉query I v args := by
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

theorem size (I : Input) (v : Vertex I) (args : List Bool)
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


end Ssc.D1.QueryLayout


