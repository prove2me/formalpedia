-- Prove2me | Definitions.hex_ff.hex_c6.Def_SscVisitGeometry
-- name    : SscVisitGeometry
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:53.531075+00:00
-- url     : https://prove2.me/theorems/ffc6d959-05b2-5c59-aa9a-90ea2fad792e
-- title:
--   Dimensions of an internal call
-- statement:
--   Match the dimensions read from the encoded directory with the checked graph placement.

import Definitions.hex_84.hex_eb.Def_SscBranchSelection
import Definitions.hex_5f.hex_0c.Def_SscPointNumber
import Definitions.hex_51.hex_b3.Def_SscGridTrace
import Definitions.hex_44.hex_37.Def_SscGridReference
import Definitions.hex_d2.hex_36.Def_SscBlockWords

namespace Ssc.D1.VisitGeometry

open WordCode WordFunction WordRecords NodeStore

structure Placed {d : ℕ} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (k cutoff Δ : ℕ) where
  doc : VisitGraph.Description I entry w mon k
  depth : ℕ
  precision : ℕ
  valid : doc.graph.Valid Δ
  pass : (greedyPlan doc.graph (packetLogSize (NodeDimensions.logScale I.s) depth) Δ valid).Pass I.s (phaseWidth (NodeDimensions.logScale I.s) depth) Δ

namespace Placed

variable {I entry d k cutoff Δ} {w : Fin (d+1)→Bool} {mon} (V : Placed I entry w mon k cutoff Δ)
abbrev x := VisitGraph.ctx k cutoff (2^(d+1)) I w
abbrev N := BranchSelection.node V.doc V.depth V.precision
abbrev P := CheckedChild.placement V.doc.graph V.valid V.pass
abbrev exponent (t : Grid V.P.a) := nodePrecision V.P.u V.doc.graph.edges V.precision t
abbrev low (p : ℕ) := RingCode.bitVector (p:=p) w
noncomputable abbrev trueBlock (H : PortNetwork (integralTower (wordPolynomial w) (k+1))) (p : ℕ) :=
  RingCode.encodeTower d k mon p (towerTransfer (residueHom p) (wordPolynomial w) (k+1) H.value)
noncomputable abbrev calls := fun (H : PortNetwork (integralTower (wordPolynomial w) (k+1))) (_ : H.edges<V.doc.graph.edges) p=>trueBlock (mon:=mon) H p
include V in
theorem volume : packetCopies V.doc.graph.edges V.P.a*4096^V.P.a*2^V.P.a≤3*V.doc.graph.edges := CheckedChild.volume _ _ V.pass

theorem edges : NodeFrame.M V.N=V.doc.graph.edges := BranchSelection.edgeCount ..
theorem half : NodeFrame.half (x (I:=I) (w:=w) (k:=k) (cutoff:=cutoff)) V.N=2^V.P.a := by
  unfold NodeFrame.half; rw [V.edges]; exact NodeDimensions.exactHalf V.volume

theorem current (t : Grid V.P.a) : NodeFrame.v (x (I:=I) (w:=w) (k:=k) (cutoff:=cutoff)) V.N t.val=V.exponent t := by
  unfold NodeFrame.v; rw [V.edges]; exact NodeDimensions.exactPrec V.volume t

theorem count (t : Grid V.P.a) (h : activeShift V.P.u t) :
    NodeFrame.count (x (I:=I) (w:=w) (k:=k) (cutoff:=cutoff)) V.N t.val=(GlobalModeTape.labels (p':=V.exponent t) (V.P.layout t h)).size := by
  unfold NodeFrame.count; rw [V.edges,V.current]
  exact NodeDimensions.exactCount V.volume (V.P.layout t h).coord

theorem total : 2*NodeFrame.half (x (I:=I) (w:=w) (k:=k) (cutoff:=cutoff)) V.N=2^(V.P.a+1) := by rw [V.half,pow_succ,Nat.mul_comm]

noncomputable def raw (i j : ℕ) :=
  let t : Grid V.P.a := i
  (TapeCodec.block d k (V.exponent t)).write (V.P.blockSample mon (low (w:=w)) V.precision V.calls t (PointNumber.word (d+1) j))

theorem sample (t : Grid V.P.a) (z : Fin (d+1)→Bool) :
    V.raw t.val (WordOrder.rank z)=(TapeCodec.block d k (V.exponent t)).write (V.P.blockSample mon (low (w:=w)) V.precision V.calls t z) := by
  have cast : (t.val:Grid V.P.a)=t := ZMod.natCast_zmod_val t
  unfold raw
  simp only [PointNumber.decode]
  exact congrArg (fun i : Grid V.P.a=>(TapeCodec.block d k (V.exponent i)).write (V.P.blockSample mon (low (w:=w)) V.precision V.calls i z)) cast

theorem length (i j : ℕ) : (V.raw i j).length=(k+1)*((d+1)*V.exponent (i:Grid V.P.a)) := BlockWords.width _

theorem table :
    let ctx := x (I:=I) (w:=w) (k:=k) (cutoff:=cutoff)
    framed (natWord (2*NodeFrame.half ctx V.N)) (GridTrace.rows ctx V.N V.raw (2*NodeFrame.half ctx V.N))=
      GridReference.table (d+1) (k+1) (2^(V.P.a+1)) (2^(d+1)) (fun i=>V.exponent (i:Grid V.P.a)) V.raw := by
  intro ctx
  unfold GridTrace.rows GridTrace.pairs GridTrace.collected GridReference.table
  rw [V.total]
  apply congrArg (framed _)
  apply List.flatMap_congr; intro i hi
  have number := ZMod.val_natCast_of_lt (List.mem_range.mp hi)
  have pr : NodeFrame.v ctx V.N i=V.exponent (i:Grid V.P.a) := (congrArg (NodeFrame.v ctx V.N) number).symm.trans (V.current (i:Grid V.P.a))
  change framed (framed (natWord (NodeFrame.v ctx V.N i)) ((List.range (2^(d+1))).flatMap _)) []=_
  rw [pr]
  apply congrArg (fun q=>framed (framed _ q) [])
  apply List.flatMap_congr; intro j _
  unfold NodeFrame.point
  rw [pr]
  simp only [ctx,x,VisitGraph.ctx,List.length_ofFn]

end Placed
end Ssc.D1.VisitGeometry


