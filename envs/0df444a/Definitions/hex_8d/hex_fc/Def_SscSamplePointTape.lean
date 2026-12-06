-- Prove2me | Definitions.hex_8d.hex_fc.Def_SscSamplePointTape
-- name    : SscSamplePointTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:42.778426+00:00
-- url     : https://prove2.me/theorems/8dfc876d-f837-5d3b-bfb2-f3c1cb46578e
-- title:
--   Indexed binary interpolation points
-- statement:
--   Convert the sequential interpolation counter into the dense point block in the same order as the reference word list.

import Definitions.hex_e3.hex_aa.Def_SscJetCoordinateTape
import Definitions.hex_c9.hex_16.Def_SscWordOrder
import Definitions.hex_3e.hex_7f.Def_SscHermiteIndices

namespace Ssc.D1.SamplePointTape

open WordCode WordFunction WordRecords BinaryMagnitude

def spelling (e j : ℕ) := (ChunkChoice.digits e j).reverse
def inner (bits : List Bool) (p : ℕ) := bits.flatMap (fun b=>WordSpread.field b (TowerWords.mask p))
def point (bits : List Bool) (p l : ℕ) := WordChunk.padded (l*(bits.length*p)) (inner bits p)
def indexed (e j p l : ℕ) := point (spelling e j) p l

theorem recoverWord {n : ℕ} (w : Fin n→Bool) : spelling n (WordOrder.rank w)=List.ofFn w := by
  have eq := ChunkChoice.reencode (List.ofFn w).reverse
  simp only [List.length_reverse,List.length_ofFn] at eq
  simpa only [spelling,WordOrder.rank,eq,List.reverse_reverse]

theorem asPoint {d k p : ℕ} (modulus word : Fin (d+1)→Bool) :
    point (List.ofFn word) (p+1) (k+1)=(TapeCodec.block d k (p+1)).write
      (RingCode.pointBlock (k:=k) (RingCode.bitVector modulus) word) := by
  let enc := Pointwise.words (n:=d+1) (TapeCodec.residue (p+1)).write
  let base := (RingCode.residues (p+1)).quotient (RingCode.bitVector modulus)
  let x := RingCode.bitVector (p:=p+1) word
  let w := (d+1)*(p+1)
  have z : enc base.zero=TowerWords.mask w := TowerWords.innerZero _ _
  have len : (enc x).length=w := Pointwise.length _ (fun _=>by simp [TapeCodec.residue]) _
  have rest : (List.replicate k base.zero).flatMap enc=List.replicate (k*w) false := by
    change Pointwise.words enc (Vector.replicate k base.zero)=_
    exact HornerRun.zerosPacked enc base.zero w k z
  have vec : (RingCode.constantRow base k x).toList=x::List.replicate k base.zero := by
    simp [RingCode.constantRow,Vector.toList_ofFn,List.ofFn_succ]
  have val : inner (List.ofFn word) (p+1)=enc x := (TowerWords.modulus p word).symm
  change WordChunk.padded ((k+1)*((List.ofFn word).length*(p+1))) (inner (List.ofFn word) (p+1))=
    (RingCode.constantRow base k x).toList.flatMap enc
  rw [vec,List.flatMap_cons,rest,val,List.length_ofFn,
    show (k+1)*((d+1)*(p+1))=(enc x).length+k*w by rw [len]; change (k+1)*w=w+k*w; ring,EntryEncoding.padZero]

variable {n} {j e p l : Store n→ℕ} {x : Store n→List Bool}
noncomputable def spell (alu : Sound) (E : Number e) (J : Number j) : Routine (fun s=>spelling (e s) (j s)) :=
  (reverse (pad (BinaryNat.fromNumber alu J) E)).convert (fun s=>by simp [spelling,padDigits])

def make (X : Routine x) (P : Number p) (L : Number l) : Routine (fun s=>point (x s) (p s) (l s)) := by
  let spread := three (checked (TowerFunction.configure 6)) X P L
  apply (pad spread (times L (times (size X) P))).convert
  intro s
  apply congrArg (WordChunk.padded _)
  exact (TowerFunction.ready (x s) (p s) (l s)).modulus

noncomputable def number (alu : Sound) (E : Number e) (J : Number j) (P : Number p) (L : Number l) :
    Routine (fun s=>indexed (e s) (j s) (p s) (l s)) := make (spell alu E J) P L

theorem ordered {n : ℕ} {A : Type} (f : ℕ→List A) (g : (Fin n→Bool)→List A)
    (eq : ∀w,f (WordOrder.rank w)=g w) :
    (List.range (2^n)).flatMap f=(RingCode.bitWords n).flatMap g := by
  rw [←WordOrder.ranks,List.flatMap_map]
  exact List.flatMap_congr (fun w _=>eq w)

end Ssc.D1.SamplePointTape


