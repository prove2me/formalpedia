-- Prove2me | Definitions.hex_bd.hex_b2.Def_SscGridHorner
-- name    : SscGridHorner
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:57.498377+00:00
-- url     : https://prove2.me/theorems/bdb2c6ca-b4d3-5dd3-8c5f-27fa3e28081e
-- title:
--   Evaluation of the grid polynomial
-- statement:
--   A bounded single-tape computation of the sampled grid weight using successive Horner updates.

import Definitions.hex_54.hex_8c.Def_SscGridSample

namespace Ssc.D1.GridSample

open WordCode WordCode.WordFunction CoefficientList

theorem source {α β} (xs : List α) (zero : α) (f : α→β→β) (y : β) :
    (List.range xs.length).foldr (fun i acc=>f (CoefficientList.get zero xs i) acc) y=xs.foldr f y := by
  have eq : (List.range xs.length).map (fun i=>CoefficientList.get zero xs i)=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [CoefficientList.get,List.getElem?_eq_getElem hj]
  rw [←List.foldr_map,eq]

theorem blockLength {d k p : ℕ} (x : SampleBlock d k p) : ((TapeCodec.block d k p).write x).length=(k+1)*((d+1)*p) :=
  Pointwise.length _ (Pointwise.length _ (fun _=>by simp [TapeCodec.residue])) x

theorem atCoeff (p : ℕ) (xs : List ℚ) (j : ℕ) (hi : j<xs.length) (ok : ∀q∈xs,Odd (Rat.den q)) :
    rawResidue p (atIndex (table BinaryRat.write xs) j)=(TapeCodec.residue p).write (rationalResidue p (CoefficientList.get 0 xs j)) := by
  simp only [rawResidue,atIndex,fieldTable,CoefficientList.get,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,BinaryRat.read]
  rw [ResidueFunction.reduction p xs[j] (ok _ (List.getElem_mem hi))]

theorem stepOn (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (xs : List ℚ) (ok : ∀q∈xs,Odd (Rat.den q))
    (z y : SampleBlock d k (p+1)) (i : ℕ) (hi : i<xs.length) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    let q := CoefficientList.get 0 xs (xs.length-1-i)
    evalStep (List.ofFn w) (p+1) (k+1) (enc z) (table BinaryRat.write xs) i (enc y)=
      enc (ops.add (RingCode.towerScalar low (rationalResidue (p+1) q)) (ops.mul z y)) := by
  dsimp only
  rw [evalStep,widthTable,atCoeff _ _ _ (by omega) ok,scalar,TowerFunction.applied sound,TowerFunction.applied sound]; rfl

theorem fromTable (sound : TowerFunction.Sound) {d k p : ℕ} (w : Fin (d+1)→Bool)
    (xs : List ℚ) (ok : ∀q∈xs,Odd (Rat.den q)) (z : SampleBlock d k (p+1)) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    let hornerStep := fun q acc=>ops.add (RingCode.towerScalar low (rationalResidue (p+1) q)) (ops.mul z acc)
    horner ![List.ofFn w,natWord (p+1),natWord (k+1),enc z,table BinaryRat.write xs]=enc (xs.foldr hornerStep ops.zero) := by
  let low := RingCode.bitVector (p:=p+1) w
  let ops := RingCode.tower (t:=k) (p+1) low
  let enc := (TapeCodec.block d k (p+1)).write
  let e := fun q acc=>ops.add (RingCode.towerScalar low (rationalResidue (p+1) q)) (ops.mul z acc)
  let f := fun i acc=>e (CoefficientList.get 0 xs i) acc
  let u := fun i=>enc (descending xs.length f ops.zero i)
  let cap := blockSize (List.ofFn w) (p+1) (k+1)
  let s : Store 5 := ![List.ofFn w,natWord (p+1),natWord (k+1),enc z,table BinaryRat.write xs]
  let next := fun t : Store 7=>evalStep (t 2) (t 3).length (t 4).length (t 5) (t 6) (t 0).length (t 1)
  have capEq : cap=(k+1)*((d+1)*(p+1)) := by simp [cap,blockSize]
  have zero : WordChunk.padded cap []=u 0 := by
    change WordChunk.padded cap []=enc ops.zero
    rw [show WordChunk.padded cap []=List.replicate cap false by simpa using EntryEncoding.padZero [] cap,capEq]
    exact (TowerWords.blockZero low).symm
  have nxt (i : ℕ) (hi : i<xs.length) : next (Fin.cons (natWord i) (Fin.cons (u i) s))=u (i+1) := by
    change evalStep (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length (enc z) (table BinaryRat.write xs) (natWord i).length (u i)=_
    simp only [lengthNat]
    exact stepOn sound w xs ok z _ i hi
  have bounded (i : ℕ) (_ : i≤xs.length) : (u i).length≤cap := by
    rw [capEq]; exact (blockLength _).le
  have out := WordFold.trace next s u xs.length cap nxt bounded
  have result : horner s=u xs.length := by
    change WordFold.run next s (WordChunk.padded (blockSize (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length) [])
      (width (table BinaryRat.write xs)) (blockSize (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length)=_
    simp only [lengthNat,widthTable]; rw [zero]; exact out
  change horner s=enc (xs.foldr e ops.zero)
  rw [result]; change enc (descending xs.length f ops.zero xs.length)=_
  rw [composition,source xs 0 e]

end Ssc.D1.GridSample


