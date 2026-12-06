-- Prove2me | Definitions.hex_5b.hex_0d.Def_SscSampleCache
-- name    : SscSampleCache
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:04.485439+00:00
-- url     : https://prove2.me/theorems/5b0d8c1a-90f4-50f6-aec9-d987822bb9ea
-- title:
--   Tabulate packed interpolants once per grid shift
-- statement:
--   Transform each row of sample pairs into a packed coefficient list at its own precision, then reuse that table for every parent coordinate.

import Definitions.hex_59.hex_8f.Def_SscInterpolantTape
import Definitions.hex_f5.hex_d9.Def_SscHermiteBlock

namespace Ssc.D1.SampleCache

open WordCode WordFunction WordRecords JetCoordinateTape

def interpolate (N : ℕ) (w : List Bool) (l : ℕ) (input : List Bool) :=
  CoefficientList.emit N (fun t=>
    let row := CoefficientList.field input t
    framed (start row) (InterpolantTape.compute w (start row).length l (rest row)))

def recover (N c u h p l : ℕ) (w input : List Bool) :=
  HermiteBlock.block N c u h p w.length l (interpolate N w l input)

variable {n : ℕ} {w x : Store n→List Bool} {N c u h p l : Store n→ℕ}

noncomputable def table (D : Number N) (W : Routine w) (L : Number l) (X : Routine x) :
    Routine (fun s=>interpolate (N s) (w s) (l s) (x s)) := by
  let i := size (argument (0:Fin (n+1)))
  let r := selectWord (tailWords (lift X)) i
  let interp := InterpolantTape.routine (lift W) (size (firstWord r)) (lift L) (tailWords r)
  apply (emit (framedWord (firstWord r) interp) D).convert
  intro s
  simp only [interpolate,CoefficientList.field,PackingPair.index,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def routine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (P : Number p) (L : Number l) (W : Routine w) (X : Routine x) :
    Routine (fun s=>recover (N s) (c s) (u s) (h s) (p s) (l s) (w s) (x s)) :=
  HermiteBlock.routine alu D C U H P (size W) L (table D W L X)

def pairs {d k p : ℕ} (w : Fin (d+1)→Bool) (samples : (Fin (d+1)→Bool)→SampleBlock d k p) :=
  PivotTable.packed (TapeCodec.block d k p).write (InterpolationMachine.sampleRows (RingCode.bitVector w) samples)

def payload {a d k : ℕ} (w : Fin (d+1)→Bool) {v : Grid a→ℕ}
    (samples : ∀t : Grid a,(Fin (d+1)→Bool)→SampleBlock d k (v t)) :=
  CoefficientList.emit (2^(a+1)) (fun (j : ℕ)=>framed (natWord (v (j:Grid a))) (pairs w (samples (j:Grid a))))

theorem exactTable {a d k : ℕ} (w : Fin (d+1)→Bool) {v : Grid a→ℕ}
    (samples : ∀t : Grid a,(Fin (d+1)→Bool)→SampleBlock d k (v t))
    (jets : ∀t : Grid a,List (SampleBlock d k (v t)))
    (correct : ∀t,InterpolantTape.compute (List.ofFn w) (v t) (k+1) (pairs w (samples t))=
      (jets t).flatMap (TapeCodec.block d k (v t)).write) :
    interpolate (2^(a+1)) (List.ofFn w) (k+1) (payload w samples)=HermiteBlock.cache jets := by
  unfold interpolate HermiteBlock.cache CoefficientList.emit
  apply congrArg (framed _)
  unfold arrayWords
  apply List.flatMap_congr
  intro j mem
  dsimp only
  rw [payload,JetCoordinateTape.lookupEmit _ _ _ (List.mem_range.mp mem),(split ..).1,(split ..).2,lengthNat,correct]
  rfl

end Ssc.D1.SampleCache


