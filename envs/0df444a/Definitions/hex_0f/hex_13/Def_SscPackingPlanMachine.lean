-- Prove2me | Definitions.hex_0f.hex_13.Def_SscPackingPlanMachine
-- name    : SscPackingPlanMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:19.73663+00:00
-- url     : https://prove2.me/theorems/0f130996-1683-5353-b6e1-a193195574dd
-- title:
--   Uniform computation of a recursive packing layout
-- statement:
--   Returns both vertex-label lists and the full placement table from an encoded endpoint list and packet width.

import Definitions.hex_c2.hex_54.Def_SscPlacementTable
import Definitions.hex_00.hex_ed.Def_SscMarkedColoring

namespace Ssc.D1.PackingPlanMachine

open WordCode WordCode.WordFunction WordCode.WordProcedure WordRecords PackingChoice ColorSweep PlacementTable

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def request (a l r : ℕ) (g : List Bool) := framed (natWord a) (ColorMachine.request l r g)

def reply (x : List Bool) :=
  let a := start x
  let lc := start (rest x)
  let rc := start (rest (rest x))
  let graph := rest (rest (rest x))
  framed (ColorMachine.colors.eval ![graph,lc,rc]) (addressTable (MarkedColoring.markings graph lc rc) a.length)

attribute [local irreducible] ColorMachine.colors MarkedColoring.compute packAddresses

def compute : Routine (fun s : Store 1=>reply (s 0)) :=
  let x := argument (0:Fin 1)
  let a := firstWord x
  let p := tailWords x
  let lc := firstWord p
  let t := tailWords p
  let rc := firstWord t
  let graph := tailWords t
  let c := three (checked ColorMachine.colors) graph lc rc
  let m := three MarkedColoring.compute graph lc rc
  framedWord c (two packAddresses m a)

def answer {l r e a : ℕ} (ends : Fin e→Fin l×Fin r) :=
  let colors := greedyColoring ends (64^a) (Nat.pow_pos (by decide : 0<64))
  let labels := fun j=>labelDigits (edgeColor ends colors j)
  let pos : 0<packetCopies e a := Nat.zero_lt_succ _
  let entry (i : Fin e) := let p := assignedSlot pos labels i; PlacementTable.record (PlacementDigits.keyNumber p.1) p.2.val
  framed (ColorMachine.response colors) (stream ((List.finRange e).map entry) [])

theorem result {l r e a : ℕ} (ends : Fin e→Fin l×Fin r) (room : packetCopies e a*4096^a*2^a≤3*e) :
    reply (request a l r (graph ends (initial l r (64^a))))=answer (a:=a) ends := by
  let c := greedyColoring ends (64^a) (Nat.pow_pos (by decide : 0<64))
  let k := 64^a
  have hk : 0<k := Nat.pow_pos (by decide)
  let m := graph ends (initial l r k)
  let g := graph ends (some ∘ c.1,some ∘ c.2)
  have table := ColorMachine.tables hk ends (natWord l) (natWord r) (lengthNat _) (lengthNat _)
  have marked := MarkedColoring.colored hk ends (natWord l) (natWord r) (lengthNat _) (lengthNat _)
  have count : cells g=e := (congrArg List.length (PackingScore.parameters (k:=k) (PackingPair.edge ends (some ∘ c.1) (some ∘ c.2))).2.1).trans List.length_replicate
  have decoded : reply (request a l r m)=framed (ColorMachine.response c) (addressTable g a) := by
    simp only [reply,request,ColorMachine.request,WordRecords.split,lengthNat]
    change framed (ColorMachine.colors.eval ![m,natWord l,natWord r]) (addressTable (MarkedColoring.markings m (natWord l) (natWord r)) a)=_
    rw [table,marked]; rfl
  rw [decoded]
  unfold answer addressTable
  have rangeEq : (List.finRange e).map Fin.val=List.range e := by simp
  rw [count,←rangeEq,List.map_map]
  apply congrArg (framed _)
  apply congrArg (fun ls=>stream ls [])
  apply congrArg ((List.finRange e).map)
  funext i
  exact PlacementTable.correct ends c i room

end Ssc.D1.PackingPlanMachine


