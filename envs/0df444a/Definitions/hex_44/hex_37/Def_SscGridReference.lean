-- Prove2me | Definitions.hex_44.hex_37.Def_SscGridReference
-- name    : SscGridReference
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:20.373608+00:00
-- url     : https://prove2.me/theorems/44373138-4d5a-503c-ab5c-2edaa16886b7
-- title:
--   The physical interpolation table
-- statement:
--   Relate the numerical row and point order to the input layout of interpolation and Hermite recombination.

import Definitions.hex_8d.hex_fc.Def_SscSamplePointTape
import Definitions.hex_5b.hex_0d.Def_SscSampleCache

namespace Ssc.D1.GridReference

open WordCode WordFunction WordRecords

def table (deg levels N points : ℕ) (prec : ℕ→ℕ) (raw : ℕ→ℕ→List Bool) :=
  framed (natWord N) ((List.range N).flatMap (fun t=>framed (framed (natWord (prec t))
    ((List.range points).flatMap (fun j=>SamplePointTape.indexed deg j (prec t) levels++raw t j))) []))

theorem pairs {d k p} (w : Fin (d+1)→Bool) (pos : 0<p) (values : (Fin (d+1)→Bool)→SampleBlock d k p)
    (raw : ℕ→List Bool) (correct : ∀z,raw (WordOrder.rank z)=(TapeCodec.block d k p).write (values z)) :
    (List.range (2^(d+1))).flatMap (fun j=>SamplePointTape.indexed (d+1) j p (k+1)++raw j)=SampleCache.pairs w values := by
  cases p with
  | zero => omega
  | succ p =>
    unfold SampleCache.pairs PivotTable.packed InterpolationMachine.sampleRows
    rw [List.flatMap_map]
    apply SamplePointTape.ordered
    intro z
    change SamplePointTape.point (SamplePointTape.spelling (d+1) (WordOrder.rank z)) (p+1) (k+1)++raw (WordOrder.rank z)=_++_
    rw [SamplePointTape.recoverWord,SamplePointTape.asPoint w z,correct]

theorem packedGrid {a d k} (w : Fin (d+1)→Bool) (v : Grid a→ℕ) (pos : ∀t,0<v t)
    (values : ∀t,(Fin (d+1)→Bool)→SampleBlock d k (v t)) (raw : ℕ→ℕ→List Bool)
    (correct : ∀t z,raw t.val (WordOrder.rank z)=(TapeCodec.block d k (v t)).write (values t z)) :
    table (d+1) (k+1) (2^(a+1)) (2^(d+1)) (fun i=>v (i:Grid a)) raw=SampleCache.payload w values := by
  unfold table SampleCache.payload CoefficientList.emit arrayWords
  apply congrArg (framed _)
  apply List.flatMap_congr; intro i hi
  let t : Grid a := i
  have eq : t.val=i := ZMod.val_natCast_of_lt (List.mem_range.mp hi)
  have vals := pairs w (pos t) (values t) (raw i) (fun z=>(congrArg (fun j=>raw j (WordOrder.rank z)) eq).symm.trans (correct t z))
  exact congrArg (fun tail=>framed (framed (natWord (v t)) tail) []) vals

end Ssc.D1.GridReference


