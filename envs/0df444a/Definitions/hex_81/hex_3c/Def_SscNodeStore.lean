-- Prove2me | Definitions.hex_81.hex_3c.Def_SscNodeStore
-- name    : SscNodeStore
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:51.564168+00:00
-- url     : https://prove2.me/theorems/813cf8f6-6386-5e55-98fa-a67b0e9f2e06
-- title:
--   Encoded parameters and node frames
-- statement:
--   Read and update the packed fields of the suspended graph computation.

import Definitions.hex_bc.hex_16.Def_SscNodeLoop
import Definitions.hex_c1.hex_ac.Def_SscReturnStack

namespace Ssc.D1.NodeStore

open WordCode WordFunction WordRecords FrameExpr

abbrev Word := List Bool
abbrev Frame := Store 13

structure Parameters where
  modulus : Word
  levels : ℕ
  scale : ℕ
  cutoff : ℕ
  points : ℕ
  initial : ℕ
  body : Word

def Parameters.fields (x : Parameters) : Store 7 :=
  ![x.modulus,natWord x.levels,natWord x.scale,natWord x.cutoff,natWord x.points,natWord x.initial,x.body]

def input (x : Parameters) (f : Frame) : Store 2 := ![packed x.fields,packed f]

def update {k} (f : Store k) (changes : List (ℕ×Word)) : Store k := fun i=>(changes.lookup i.val).getD (f i)

theorem lookupEdits {n} (s : Store n) (edits : List (ℕ×Expr n)) (i : ℕ) :
    (edits.map (fun (j,x)=>(j,x.value s))).lookup i=(edits.lookup i).map (fun x=>x.value s) := by
  induction edits with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j,x⟩ := e
    cases h : i == j <;> simp only [List.map_cons,List.lookup,h,ih,Option.map_some]

theorem rewriteFrame {k n} (x : Expr n) (s : Store n) (f : Store k) (eq : x.value s=packed f) (edits : List (ℕ×Expr n)) :
    (replace x k edits).value s=packed (update f (edits.map (fun (j,y)=>(j,y.value s)))) := by
  rw [replaceValue,packed,List.ofFn_eq_map]
  apply congrArg (fun rows=>stream rows [])
  rw [show List.range k=(List.finRange k).map Fin.val by simp,List.map_map]
  apply List.map_congr_left; intro i _
  change ((edits.lookup i.val).getD (atField x i.val)).value s=_
  rw [update,lookupEdits]
  cases h : edits.lookup i.val with
  | none => simpa only [Option.getD_none,Option.map_none,fieldValue,eq,packed] using (PackingScore.atIndex f i)
  | some y => rfl

theorem reads (x : Parameters) (f : Frame) (i : Fin 13) :
    (NodeLoop.field i.val).value (input x f)=f i := PackingScore.atIndex f i

theorem params (x : Parameters) (f : Frame) (i : Fin 7) :
    (NodeLoop.par i.val).value (input x f)=x.fields i := PackingScore.atIndex x.fields i

theorem edited (x : Parameters) (f : Frame) (phase : ℕ) (edits : List (ℕ×NodeLoop.E)) :
    (NodeLoop.edit phase edits).value (input x f)=packed (update f ((0,natWord phase)::edits.map (fun (j,y)=>(j,y.value (input x f))))) :=
  rewriteFrame NodeLoop.current (input x f) f rfl _

theorem newFrame {n} (graph depth prec : Expr n) (s : Store n) :
    (NodeLoop.fresh graph depth prec).value s=packed (![natWord 0,graph.value s,depth.value s,prec.value s,
      natWord 0,natWord 0,[],[],[],[],[],natWord 0,[]]:Frame) := rfl

theorem command {n} (op : ℕ) (arg trail : Expr n) (s : Store n) :
    (NodeLoop.command op arg trail).value s=ReturnStack.state op (arg.value s) (trail.value s) := rfl

theorem stage (x : Parameters) (f : Frame) (alu : BinaryMagnitude.Sound) :
    (NodeLoop.instruction alu).value (input x f)=
      (if (f 0).length=0 then NodeLoop.enter else if (f 0).length=1 then NodeLoop.startRow alu else
       if (f 0).length=2 then NodeLoop.nextPoint alu else if (f 0).length=3 then NodeLoop.nextMode alu else NodeLoop.nextGroup alu).value (input x f) := by
  let s := input x f
  have phase : NodeLoop.phase.value s=f 0 := reads x f 0
  change (if decide ((NodeLoop.phase.value s).length=(natWord 0).length) then _ else
    if decide ((NodeLoop.phase.value s).length=(natWord 1).length) then _ else
    if decide ((NodeLoop.phase.value s).length=(natWord 2).length) then _ else
    if decide ((NodeLoop.phase.value s).length=(natWord 3).length) then _ else _)=_
  rw [phase]; simp only [lengthNat,decide_eq_true_eq]
  by_cases h0 : (f 0).length=0 <;> by_cases h1 : (f 0).length=1 <;>
    by_cases h2 : (f 0).length=2 <;> by_cases h3 : (f 0).length=3 <;> simp only [h0,h1,h2,h3,if_true,if_false]
  all_goals rfl

end Ssc.D1.NodeStore


