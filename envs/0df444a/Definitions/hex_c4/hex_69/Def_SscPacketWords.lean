-- Prove2me | Definitions.hex_c4.hex_69.Def_SscPacketWords
-- name    : SscPacketWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.11574+00:00
-- url     : https://prove2.me/theorems/c4696a78-aec7-5003-a0ea-e99431150d42
-- title:
--   Fixed-width counter words for the affine packet expansion
-- statement:
--   A row digit chooses its constant or a named mode. Fixed-width binary counter words encode the complete choice in a packet, and a single valid word determines one ring summand.

import Definitions.hex_88.hex_f0.Def_SscPacketEntry
import Definitions.hex_9b.hex_b7.Def_SscCounter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log

namespace Ssc.D1

/-- Constant term has digit zero. A successor digit chooses the corresponding mode.
Only a single term is evaluated for a given row-choice word. -/
def packetChoice {R : Type} [CommSemiring R] {m : ℕ} :
    (rows : List (R × (Fin m → R))) → (Fin m → ℕ) → (Fin rows.length → Fin (m+1)) → R
  | [], target, _ => if ∀ i, target i=0 then 1 else 0
  | row::rows, target, pick =>
    Fin.cases (row.1*packetChoice rows target (fun j=>pick j.succ))
      (fun i=>if target i=0 then 0 else row.2 i*packetChoice rows
        (fun j=>if j=i then target j-1 else target j) (fun j=>pick j.succ)) (pick 0)

def choiceBits (rows modes : ℕ) := rows*Nat.clog 2 (modes+1)

def choiceWord {rows modes : ℕ} (choice : Fin rows → Fin (modes+1)) : List Bool :=
  let rank := (finFunctionFinEquiv choice).val
  (List.finRange (choiceBits rows modes)).map (fun i => rank.testBit i.val)

def choiceAt (rows modes rank : ℕ) : Option (Fin rows→Fin (modes+1)) :=
  if h : rank<(modes+1)^rows then some (finFunctionFinEquiv.symm ⟨rank,h⟩) else none

/-- Out-of-range counter values contribute zero. -/
def choiceContribution {R : Type} [CommSemiring R] {m : ℕ}
    (rows : List (R × (Fin m→R))) (target : Fin m→ℕ) (rank : ℕ) : R :=
  ((choiceAt rows.length m rank).map (packetChoice rows target)).getD 0

end Ssc.D1


