-- Prove2me | Definitions.hex_4b.hex_99.Def_SscDirectoryFrame
-- name    : SscDirectoryFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:19.330189+00:00
-- url     : https://prove2.me/theorems/4b99c786-e963-5cfe-b52c-3684b140e2bf
-- title:
--   Converting a port directory to a contraction frame
-- statement:
--   Turns an indexed directory back into the exact frame bytes read by the leaf evaluator, preserving all port and tag orders.

import Definitions.hex_28.hex_8e.Def_SscEndpointMachine
import Definitions.hex_1d.hex_44.Def_SscWordTabulation
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

namespace Ssc.D1.DirectoryFrame

open WordCode WordCode.WordFunction WordCode.WordRecords PortDirectory EndpointMachine

def natural {n} {f : Store n→ℕ} (F : Number f) : Routine (fun s=>TapeCodec.natural.write (f s)) :=
  join F (literal [false])

def compactRow (raw : List Bool) :=
  TapeCodec.natural.write (degree raw)++((List.range (degree raw)).flatMap (fun j=>TapeCodec.natural.write (portAt raw j))++rest raw)

noncomputable def flattenRow {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>compactRow (f s)) :=
  let rows := tabulate (natural (edgeWord (lift F) (size (argument 0)))) (degreeWord F)
  (join (natural (degreeWord F)) (join rows (tailWords F))).convert (fun s=>by
    simp only [compactRow,Fin.tail_cons,Fin.cons_zero,lengthNat])

def compactSide (table : List Bool) (n : ℕ) := (List.range n).flatMap (fun j=>compactRow (PackingPair.index j table))

noncomputable def flattenSide {n} {f : Store n→List Bool} {v : Store n→ℕ} (F : Routine f) (V : Number v) :
    Routine (fun s=>compactSide (f s) (v s)) :=
  (tabulate (flattenRow (selectWord (lift F) (size (argument 0)))) V).convert (fun s=>by
    simp only [compactSide,PackingPair.index,Fin.tail_cons,Fin.cons_zero,lengthNat])

def frame (raw : List Bool) :=
  TapeCodec.natural.write (edges raw)++(TapeCodec.natural.write (left raw)++(TapeCodec.natural.write (right raw)++
    (compactSide (ltape raw) (left raw)++compactSide (rtape raw) (right raw))))

noncomputable def flatten {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>frame (f s)) :=
  join (natural (readEdges F)) (join (natural (readLeft F)) (join (natural (readRight F))
    (join (flattenSide (leftSide F) (readLeft F)) (flattenSide (rightSide F) (readRight F)))))

theorem compact {e} (ps : List (Fin e)) (tag : List Bool) :
    compactRow (row ps tag)=TapeCodec.natural.write ps.length++(ps.flatMap (fun j=>TapeCodec.natural.write j.val)++tag) := by
  obtain ⟨len,tail,get⟩ := rowFields ps tag
  unfold compactRow
  rw [len,tail,show List.range ps.length=(List.finRange ps.length).map Fin.val by simp,List.flatMap_map]
  have replace : (List.finRange ps.length).flatMap (fun j=>TapeCodec.natural.write (portAt (row ps tag) j.val))=
      (List.finRange ps.length).flatMap (fun j=>TapeCodec.natural.write ps[j.val].val) := by
    apply List.flatMap_congr
    intro j _; rw [get]
  have all : (List.finRange ps.length).map (fun j=>ps[j.val])=ps := by
    simpa only [←List.ofFn_eq_map] using (List.ofFn_getElem (xs:=ps))
  have list := congrArg (List.flatMap (fun j : Fin e=>TapeCodec.natural.write j.val)) all
  rw [List.flatMap_map] at list
  exact congrArg (fun y=>TapeCodec.natural.write ps.length++(y++tag)) (replace.trans list)

theorem forSide {v e} (ps : Fin v→List (Fin e)) (tags : Fin v→List Bool) :
    compactSide (side ps tags) v=(List.finRange v).flatMap (fun j=>TapeCodec.natural.write (ps j).length++
      ((ps j).flatMap (fun x=>TapeCodec.natural.write x.val)++tags j)) := by
  unfold compactSide
  rw [show List.range v=(List.finRange v).map Fin.val by simp,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have idx : PackingPair.index j.val (side ps tags)=row (ps j) (tags j) := PackingScore.atIndex _ j
  change compactRow (PackingPair.index j.val (side ps tags))=_
  rw [idx,compact]

theorem network {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) :
    let leftData := side G.leftPort (fun i=>(refs (.inl i)).write)
    let rightData := side G.rightPort (fun i=>(refs (.inr i)).write)
    frame (envelope G.edges G.left G.right leftData rightData)=G.frameBits refs := by
  have vals := EndpointMachine.fields G.edges G.left G.right (side G.leftPort (fun i=>(refs (.inl i)).write)) (side G.rightPort (fun i=>(refs (.inr i)).write))
  dsimp only [frame]
  rw [vals.1,vals.2.1,vals.2.2.1,vals.2.2.2.1,vals.2.2.2.2,forSide,forSide]
  rfl

end Ssc.D1.DirectoryFrame


