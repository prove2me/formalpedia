-- Prove2me | Definitions.hex_cc.hex_99.Def_SscTourTuple
-- name    : SscTourTuple
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:37:05.979679+00:00
-- url     : https://prove2.me/theorems/cc996db3-d920-58cd-89aa-6c02fbfa2542
-- title:
--   Fixed-width tuple enumeration
-- statement:
--   Encode finite vectors by binary words and enumerate all possibilities of the declared width.

import Definitions.hex_6a.hex_8e.Def_SscHamColorWords

namespace Ssc.TourTuple

open D1 WordCode WordFunction Segments SetMask CoverQueryTask

def width (bound entries : ℕ) := entries*CoverGuess.precision bound
def listing (bound count : ℕ) (f : ℕ→ℕ) := concat count (fun i=>PascalTape.digit (CoverGuess.precision bound) (f i))

theorem length (bound count : ℕ) (f : ℕ→ℕ) : (listing bound count f).length=width bound count := by
  simp [listing,Segments.length,offset,PascalTape.digitWidth,width]

theorem reads {bound count : ℕ} (f : ℕ→ℕ) (small : ∀i<count,f i≤bound) {i : ℕ} (hi : i<count) :
    CoverGuess.value bound (listing bound count f) i=f i := by
  let p := CoverGuess.precision bound
  let part (j : ℕ) := PascalTape.digit p (f j)
  have size (j : ℕ) : (part j).length=p := PascalTape.digitWidth ..
  have seg := Segments.select part hi
  simp only [size,offset,Finset.sum_const,Finset.card_range,smul_eq_mul] at seg
  have room : f i<2^p := (Nat.lt_succ_of_le (small i hi)).trans_le (Nat.le_pow_clog (by decide : 1<2) _)
  change min bound (bitsValue (BlockDigits.slice (concat count part) (i*p) p))=f i
  rw [seg,UnrankWord.value _ _ room,Nat.min_eq_right (small i hi)]

theorem covers {bound count : ℕ} (f : ℕ→ℕ) (small : ∀i<count,f i≤bound) :
    ∃t<2^width bound count,∀i<count,CoverGuess.value bound (AssignmentTask.cursor (width bound count) t) i=f i := by
  let w := listing bound count f
  have len : w.length=width bound count := length ..
  have h : bitsValue w<2^width bound count := by rw [←len];exact WordCounter.below _
  have eq : AssignmentTask.cursor (width bound count) (bitsValue w)=w := by
    rw [AssignmentTask.cursor,Nat.mod_eq_of_lt h]
    exact ChunkChoice.equalWord _ _ ((ChunkChoice.width ..).trans len.symm) (ChunkChoice.decode _ _ h)
  exact ⟨_,h,fun _ hi=>eq.symm ▸ reads f small hi⟩

end Ssc.TourTuple


