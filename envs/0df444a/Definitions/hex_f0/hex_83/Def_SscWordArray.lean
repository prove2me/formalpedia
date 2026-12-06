-- Prove2me | Definitions.hex_f0.hex_83.Def_SscWordArray
-- name    : SscWordArray
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:10.887125+00:00
-- url     : https://prove2.me/theorems/f0833b08-5d85-5539-b927-97705285edb8
-- title:
--   Writing an array of computed records
-- statement:
--   Compiles an array comprehension and identifies its tape output with the finite indexed family of records.

import Definitions.hex_1d.hex_44.Def_SscWordTabulation

namespace Ssc.WordCode.WordFunction

open WordRecords

def arrayWords (n : ℕ) (f : ℕ→List Bool) := (List.range n).flatMap (fun i=>framed (f i) [])

noncomputable def writeArray {n} {f : Store (n+1)→List Bool} {d : Store n→ℕ} (F : Routine f) (D : Number d) :
    Routine (fun s=>arrayWords (d s) (fun i=>f (Fin.cons (natWord i) s))) :=
  tabulate (framedWord F (literal [])) D

theorem arrayEq {n} (f : ℕ→List Bool) (g : Fin n→List Bool) (same : ∀j : Fin n,f j.val=g j) :
    arrayWords n f=packed g := by
  let ls := List.finRange n
  have frames (vs : List (Fin n)) : vs.flatMap (fun i=>framed (f i.val) [])=stream (vs.map g) [] := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,ih,same]
      change framed (g v) []++stream (vs.map g) []=framed (g v) (stream (vs.map g) [])
      simp [framed,List.append_assoc]
  unfold arrayWords packed
  rw [show List.range n=(List.finRange n).map Fin.val by simp,List.flatMap_map,List.ofFn_eq_map]
  exact frames _

end Ssc.WordCode.WordFunction


