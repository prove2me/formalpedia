-- Prove2me | Definitions.hex_9b.hex_8e.Def_SscPacketSweepChoices
-- name    : SscPacketSweepChoices
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:08.668472+00:00
-- url     : https://prove2.me/theorems/9b8e6831-6dde-5047-9ec4-2345cbab732b
-- title:
--   Coefficient sum over physical words
-- statement:
--   The mathematical coefficient is reindexed by the binary counter words.

import Definitions.hex_9d.hex_a6.Def_SscPacketSweepAlgebra
import Definitions.hex_23.hex_2b.Def_SscChunkRead

namespace Ssc.D1.PacketSweep

def pairFields {A m} (w : ℕ) : List (PacketRow A m)→List Bool→List (PacketRow A m × List Bool)
  | [],_ => []
  | a::xs,raw => (a,raw.take w)::pairFields w xs (raw.drop w)

theorem lengthFields {A m} (w : ℕ) (rows : List (PacketRow A m)) (raw : List Bool) :
    (pairFields w rows raw).length=rows.length := by induction rows generalizing raw <;> simp_all [pairFields]

theorem sourceFields {A m} (codec : TapeCodec A) (w : ℕ) (rows : List (PacketRow A m)) (raw : List Bool) :
    source codec (pairFields w rows raw)=rows.flatMap (TapeCodec.row codec m).write := by
  induction rows generalizing raw <;> simp_all [pairFields,source]

theorem fieldBytes {A m} (w : ℕ) (rows : List (PacketRow A m)) (raw : List Bool) (len : raw.length=rows.length*w) :
    counters (pairFields w rows raw)=raw ∧ ∀ x∈pairFields w rows raw,x.2.length=w := by
  induction rows generalizing raw with
  | nil => simpa [pairFields,counters] using List.length_eq_zero_iff.mp (by simpa using len)
  | cons a xs ih =>
    have long : w≤raw.length := by rw [len,List.length_cons,Nat.succ_mul]; omega
    have rest : (raw.drop w).length=xs.length*w := by rw [List.length_drop,len,List.length_cons,Nat.succ_mul]; omega
    obtain ⟨bytes,width⟩ := ih (raw.drop w) rest
    constructor
    · change raw.take w++counters (pairFields w xs (raw.drop w))=raw
      rw [bytes,List.take_append_drop]
    · intro x hx
      rcases List.mem_cons.mp hx with same|tail
      · rw [same]; simp [List.length_take,Nat.min_eq_left long]
      · exact width x tail

theorem referenceFields {A m R} [CommRing R] (ops : RingCode A) (one : A) (bits : List Bool) (read : A→R)
    (rows : List (PacketRow A m)) (w : ℕ) (raw : List Bool) (t : Fin m→ℕ) :
    reference ops one bits read (pairFields w rows raw) t=
      ChunkChoice.contribution (rows.map (readPair ops one bits read)) w raw t := by
  induction rows generalizing raw t with
  | nil => simp [pairFields,reference]
  | cons row rows ih =>
    rw [List.map_cons,ChunkChoice.consValue,pairFields,reference]
    cases d : bitsValue (raw.take w) with
    | zero => simp only [ih]
    | succ j =>
      by_cases good : j<m
      · simp only [dif_pos good,ih]; rfl
      · simp only [dif_neg good]

end Ssc.D1.PacketSweep


