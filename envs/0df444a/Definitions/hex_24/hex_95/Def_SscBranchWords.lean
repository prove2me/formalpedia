-- Prove2me | Definitions.hex_24.hex_95.Def_SscBranchWords
-- name    : SscBranchWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:34.873157+00:00
-- url     : https://prove2.me/theorems/249599cb-4922-5e49-bab9-3c5ab3c12c3c
-- title:
--   Encoded answers of the selected children
-- statement:
--   Identify the child blocks and admissible exponent tuples for the actual placement.

import Definitions.hex_ff.hex_c6.Def_SscVisitGeometry
import Definitions.hex_69.hex_20.Def_SscPointFold

namespace Ssc.D1.VisitGeometry.Placed

open WordCode WordFunction NodeStore NodeFrame

variable {I entry d k cutoff Δ} {w : Fin (d+1)→Bool} {mon} (V : Placed I entry w mon k cutoff Δ)

noncomputable def childWord (t : Grid V.P.a) (h : activeShift V.P.u t) (z : Fin (d+1)→Bool) (xs : List ℕ) (g : Fin 64) :=
  let p := V.exponent t
  (TapeCodec.block d k p).write (trueBlock (mon:=mon) (BranchSelection.lift V.P mon w p t h z g xs) p)

theorem wordRep (t : Grid V.P.a) (h : activeShift V.P.u t) (z : Fin (d+1)→Bool) (xs : List ℕ) (g : Fin 64) :
    BlockWords.represents d k (V.exponent t) (V.childWord t h z xs g) := ⟨_,rfl⟩

theorem positive (hp : 0<V.precision) (t : Grid V.P.a) : 0<V.exponent t := by dsimp [exponent,nodePrecision]; omega

theorem numericPos (hp : 0<V.precision) (t : Grid V.P.a) :
    0<NodeFrame.v (x (I:=I) (k:=k) (w:=w) (cutoff:=cutoff)) V.N t.val := (V.current t).symm ▸ V.positive hp t

theorem selection (t : Grid V.P.a) (h : activeShift V.P.u t) (xs : List ℕ)
    (chosen : xs∈PointFold.choices (x (I:=I) (k:=k) (w:=w) (cutoff:=cutoff)) V.N t.val) :
    xs.length=(GlobalModeTape.labels (p':=V.exponent t) (V.P.layout t h)).size ∧ ∀i∈xs,i<V.exponent t+1 := by
  refine ⟨(PointFold.choiceSize chosen).1.trans (V.count t h),?_⟩
  intro i hi
  have one := PointFold.eachSmall chosen hi
  unfold PointFold.budget at one
  rw [V.current] at one
  omega

end Ssc.D1.VisitGeometry.Placed


