-- Prove2me | Definitions.hex_f8.hex_de.Def_SscFamilyTrail
-- name    : SscFamilyTrail
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.889585+00:00
-- url     : https://prove2.me/theorems/f8de3e83-0d93-5ad8-ba60-1eea101ecaf3
-- title:
--   Successive steps of the enumeration
-- statement:
--   Relate successive queries to the finite stream and its exact length.

import Definitions.hex_a2.hex_69.Def_SscFamilyStream

namespace Ssc.FamilyCursor

open Colex

inductive Trail {m : ℕ} (F : Family m) : Finset (Fin m)→List (Finset (Fin m))→Prop
  | end_ {S} (done_ : next F S=none) : Trail F S []
  | later {S R more} (hit : next F S=some R) (tail : Trail F R more) : Trail F S (R::more)

theorem follows {m : ℕ} (F : Family m) (down : Downward F) (n : ℕ) (S : Finset (Fin m))
    (size : (above F S).card=n) : Trail F S (tailStream F n S) := by
  induction n generalizing S with
  | zero =>
    apply Trail.end_
    cases go : next F S with
    | none => rfl
    | some R =>
      have pos := Finset.card_pos.mpr ⟨R,(smallerTail F down S R go).1⟩
      omega
  | succ n ih =>
    cases go : next F S with
    | none => rw [noLater F down S go,Finset.card_empty] at size; omega
    | some R =>
      obtain ⟨mem,erase⟩ := smallerTail F down S R go
      have card : (above F R).card=n := by rw [erase,Finset.card_erase_of_mem mem,size]; omega
      simpa only [tailStream,go] using Trail.later go (ih R card)

end Ssc.FamilyCursor


