-- Prove2me | Definitions.hex_37.hex_ba.Def_SscNodeRules
-- name    : SscNodeRules
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:24.783512+00:00
-- url     : https://prove2.me/theorems/37ba757a-532a-5d35-aab2-0060a3e48fbf
-- title:
--   Numerical parameters of a recursive frame
-- statement:
--   The physical field operations compute the node dimension, grid, active precision, mode count and interpolation point.

import Definitions.hex_81.hex_3c.Def_SscNodeStore

namespace Ssc.D1.NodeRules

open WordCode WordFunction WordRecords NodeStore

set_option maxRecDepth 7000

abbrev run (e : NodeLoop.E) (x : Parameters) (s : Frame) := e.value (input x s)

variable (x : Parameters) (s : Frame)
@[simp] theorem phase : run NodeLoop.phase x s=s 0 := reads x s 0
@[simp] theorem dir : run NodeLoop.dir x s=s 1 := reads x s 1
@[simp] theorem depth : run NodeLoop.depth x s=s 2 := reads x s 2
@[simp] theorem prec : run NodeLoop.prec x s=s 3 := reads x s 3
@[simp] theorem shift : run NodeLoop.shift x s=s 4 := reads x s 4
@[simp] theorem sample : run NodeLoop.sample x s=s 5 := reads x s 5
@[simp] theorem rows : run NodeLoop.rows x s=s 6 := reads x s 6
@[simp] theorem pairs : run NodeLoop.pairs x s=s 7 := reads x s 7
@[simp] theorem total : run NodeLoop.total x s=s 8 := reads x s 8
@[simp] theorem frontier : run NodeLoop.frontier x s=s 9 := reads x s 9
@[simp] theorem digits : run NodeLoop.digits x s=s 10 := reads x s 10
@[simp] theorem group : run NodeLoop.group x s=s 11 := reads x s 11
@[simp] theorem product : run NodeLoop.product x s=s 12 := reads x s 12
@[simp] theorem modulus : run NodeLoop.modulus x s=x.modulus := params x s 0
@[simp] theorem levels : run NodeLoop.levels x s=natWord x.levels := params x s 1
@[simp] theorem scale : run NodeLoop.scale x s=natWord x.scale := params x s 2
@[simp] theorem cutoff : run NodeLoop.cutoff x s=natWord x.cutoff := params x s 3
@[simp] theorem points : run NodeLoop.points x s=natWord x.points := params x s 4

def M (s : Frame) := EndpointMachine.edges (s 1)
def a := packetLogSize (NodeDimensions.logScale x.scale) (s 2).length
def u := phaseWidth (NodeDimensions.logScale x.scale) (s 2).length
def half := NodeDimensions.half (M s) (a x s)
def v := NodeDimensions.precision (M s) (a x s) (u x s) (s 3).length (s 4).length
def count := NodeDimensions.count (M s) (a x s) (padicValNat 2 (s 4).length) (v x s)
def point := SamplePointTape.indexed x.modulus.length (s 5).length (v x s) x.levels

attribute [local irreducible] NodeStore.input packed PackingPair.index natWord

@[simp] theorem edges : run NodeLoop.edgeCount x s=natWord (M s) := by
  change natWord (EndpointMachine.edges (run NodeLoop.dir x s))=_
  simp only [dir,M]

@[simp] theorem dimension : run NodeLoop.dim x s=natWord (a x s) := by
  change natWord (packetLogSize (Nat.clog 2 (((run NodeLoop.scale x s).length-1)+1)) (run NodeLoop.depth x s).length)=_
  simp only [scale,depth,lengthNat,a,NodeDimensions.logScale]

@[simp] theorem width : run NodeLoop.width x s=natWord (u x s) := by
  change natWord (phaseWidth (NodeDimensions.logScale (run NodeLoop.scale x s).length) (run NodeLoop.depth x s).length)=_
  simp only [scale,depth,lengthNat,u]

@[simp] theorem halfWord : run NodeLoop.gridHalf x s=natWord (half x s) := by
  change natWord (NodeDimensions.half (run NodeLoop.edgeCount x s).length (run NodeLoop.dim x s).length)=_
  simp only [edges,dimension,lengthNat,half]

@[simp] theorem gridCount : run NodeLoop.gridCount x s=natWord (2*half x s) := by
  change natWord (2*(run NodeLoop.gridHalf x s).length)=_
  simp only [halfWord,lengthNat]

@[simp] theorem precision : run NodeLoop.v x s=natWord (v x s) := by
  change natWord (NodeDimensions.precision (run NodeLoop.edgeCount x s).length (run NodeLoop.dim x s).length
    (run NodeLoop.width x s).length (run NodeLoop.prec x s).length (run NodeLoop.shift x s).length)=_
  simp only [edges,dimension,width,prec,shift,lengthNat,v]

@[simp] theorem modes : run NodeLoop.count x s=natWord (count x s) := by
  change natWord (NodeDimensions.count (run NodeLoop.edgeCount x s).length (run NodeLoop.dim x s).length
    (padicValNat 2 (run NodeLoop.shift x s).length) (run NodeLoop.v x s).length)=_
  simp only [edges,dimension,shift,precision,lengthNat,count]

@[simp] theorem pointWord (alu : BinaryMagnitude.Sound) : run (NodeLoop.point alu) x s=point x s := by
  change SamplePointTape.indexed (run NodeLoop.modulus x s).length (run NodeLoop.sample x s).length
    (run NodeLoop.v x s).length (run NodeLoop.levels x s).length=_
  simp only [modulus,sample,precision,levels,lengthNat,point]

end Ssc.D1.NodeRules


