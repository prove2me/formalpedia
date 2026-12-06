-- Prove2me | Definitions.hex_33.hex_9d.Def_SscPackingScoreProof
-- name    : SscPackingScoreProof
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:22.20174+00:00
-- url     : https://prove2.me/theorems/339d188b-520b-5148-b095-116b1a401cb5
-- title:
--   Exact conditional score computed on tape
-- statement:
--   Relates the emitted word length to the conditional collision score for every partial coloring.

import Definitions.hex_1c.hex_11.Def_SscPackingScore

namespace Ssc.D1.PackingScore

open WordCode WordCode.WordProcedure IndexedFold PackingPair

def extend {e} (f : Fin e→ℕ) (j : ℕ) := if h : j<e then f ⟨j,h⟩ else 0

theorem sumExtend {e} (f : Fin e→ℕ) : (Finset.range e).sum (extend f)=Finset.univ.sum f := by
  rw [←Fin.sum_univ_eq_sum_range (extend f) e]
  apply Finset.sum_congr rfl
  intro j _
  simp [extend,j.isLt]

def contribution {l r e k} (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (i j : Fin e) :=
  agreeScore f (ends i).1 (ends j).1*agreeScore g (ends i).2 (ends j).2

theorem singleRow {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (i : Fin e) :
    let x := programData (k:=k) (edge ends f g)
    (row (List.replicate i.val true) x).length=Finset.univ.sum (contribution ends f g i) := by
  let rows := edge ends f g
  let x := programData (k:=k) rows
  let F := contribution ends f g i
  have p := parameters (k:=k) rows
  have clock : (count x).length=e := (congrArg List.length p.2.1).trans List.length_replicate
  have span : (colors x).length=k := (congrArg List.length p.1).trans List.length_replicate
  have base : item x (List.replicate i.val true)=rows i := itemValue rows i
  have cell (j) (h : j<e) : (term.eval ![List.replicate j true,rows i,x]).length=extend F j := by
    let u : Fin e := ⟨j,h⟩
    change (PackingPair.pairWord (rows i) (item x (List.replicate u.val true)) (colors x)).length=_
    rw [itemValue rows u,p.1,extend,dif_pos h]
    exact PackingPair.value ends f g i u
  have small (j) (h : j<e) : extend F j≤k*k := by
    rw [extend,dif_pos h]
    exact Nat.mul_le_mul (PackingPair.bound hk f _ _) (PackingPair.bound hk g _ _)
  change (emitted term (item x (List.replicate i.val true)) x ((colors x).length*(colors x).length) (count x).length).length=_
  rw [clock,span,base,IndexedFold.length term (rows i) x (k*k) (extend F) e cell small,sumExtend]

theorem correct {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) :
    (evaluate.eval ![programData (k:=k) (edge ends f g)]).length=score ends f g := by
  let rows := edge ends f g
  let x := programData (k:=k) rows
  let F (i : Fin e) := Finset.univ.sum (contribution ends f g i)
  have p := parameters (k:=k) rows
  have clock : (count x).length=e := (congrArg List.length p.2.1).trans List.length_replicate
  have span : (colors x).length=k := (congrArg List.length p.1).trans List.length_replicate
  have cell (j) (h : j<e) : (rowOp.eval ![List.replicate j true,x,x]).length=extend F j := by
    rw [extend,dif_pos h]
    exact singleRow hk ends f g ⟨j,h⟩
  have small (j) (h : j<e) : extend F j≤e*(k*k) := by
    rw [extend,dif_pos h]
    calc
      _ ≤ Finset.univ.sum (fun _ : Fin e=>k*k) := Finset.sum_le_sum (fun i _=>Nat.mul_le_mul (PackingPair.bound hk f _ _) (PackingPair.bound hk g _ _))
      _ = _ := by simp
  change (emitted rowOp x x ((count x).length*((colors x).length*(colors x).length)) (count x).length).length=_
  rw [clock,span,IndexedFold.length rowOp x x (e*(k*k)) (extend F) e cell small,sumExtend]
  rfl

end Ssc.D1.PackingScore


