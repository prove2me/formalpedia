-- Prove2me | Definitions.hex_d8.hex_c9.Def_SscNodeResume
-- name    : SscNodeResume
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:36.52789+00:00
-- url     : https://prove2.me/theorems/d8c973a6-8a75-5971-acab-988ff391422a
-- title:
--   Resuming a child product
-- statement:
--   Identify the restored parent frame and its product after a child returns a coefficient block.

import Definitions.hex_0f.hex_ae.Def_SscNodeFrame

namespace Ssc.D1.NodeResume

open WordCode WordFunction FrameExpr NodeStore

private def sub (j : Fin 2) : Expr 3 := if j=0 then FrameExpr.argument 0 else FrameExpr.argument 1
private def saved : Expr 3 := FrameExpr.argument 1
private def ans : Expr 3 := FrameExpr.argument 2
private def env : Expr 3 := FrameExpr.argument 0
private noncomputable def product : Expr 3 := ofRoutine (SampleStream.factor (atField env 0).code
  (size (compose NodeLoop.v.code (fun j=>(sub j).code))) (size (atField env 1).code) (atField saved 12).code ans.code)

set_option maxRecDepth 7000
set_option maxHeartbeats 650000
private theorem address {n} (s : Store n) (i : Fin n) : PackingPair.index i.val (packed s)=s i :=
  PackingScore.atIndex s i

private theorem productValue (z : Store 3) :
    product.value z=SampleStream.multiply (PackingPair.index 0 (z 0)) (NodeLoop.v.value ![z 0,z 1]).length
      (PackingPair.index 1 (z 0)).length (PackingPair.index 12 (z 1)) (z 2) := by
  have proj : (fun j=>(sub j).value z)= ![z 0,z 1] := by funext j; fin_cases j <;> rfl
  change SampleStream.multiply _ (NodeLoop.v.value (fun j=>(sub j).value z)).length _ _ _=_
  rw [proj]
  simp only [FrameExpr.fieldValue]
  rfl

private theorem atFrame (z : Store 3) (s : Frame) (h : z 1=packed s) :
    NodeLoop.resume.value z=packed (update s [(12,product.value z)]) :=
  rewriteFrame saved z s h [(12,product)]

attribute [local irreducible] packed

theorem value (x : Parameters) (s : Frame) (y : Word) :
    NodeLoop.resume.value ![packed x.fields,packed s,y]=packed (update s
      [(12,SampleStream.multiply x.modulus (NodeRules.v x s) x.levels (s 12) y)]) := by
  let z : Store 3 := ![packed x.fields,packed s,y]
  have mod_ : PackingPair.index 0 (packed x.fields)=x.modulus := address x.fields (0:Fin 7)
  have ell : PackingPair.index 1 (packed x.fields)=natWord x.levels := address x.fields (1:Fin 7)
  have old : PackingPair.index 12 (packed s)=s 12 := address s (12:Fin 13)
  have scale : NodeLoop.v.value (input x s)=natWord (NodeRules.v x s) := NodeRules.precision x s
  have raw := productValue z
  change product.value z=SampleStream.multiply (PackingPair.index 0 (packed x.fields)) (NodeLoop.v.value (input x s)).length
    (PackingPair.index 1 (packed x.fields)).length (PackingPair.index 12 (packed s)) y at raw
  rw [mod_,ell,old,scale,lengthNat,lengthNat] at raw
  exact (atFrame z s rfl).trans (congrArg (fun w=>packed (update s [(12,w)])) raw)

end Ssc.D1.NodeResume


