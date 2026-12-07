-- Prove2me | Definitions.hex_7f.hex_7f.Def_P08A_HornProjectionSize
-- name    : P08A_HornProjectionSize
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:07:50.09297+00:00
-- url     : https://prove2.me/theorems/7f7f7714-ec3e-504c-8f86-736d8a1a81e2
-- title:
--   Explicit Horn Projection Size Definitions
-- statement:
--   Defines a finite explicit Horn CNF list for a vector of coordinatewise Boolean specifications, along with the literal count of a clause.
-- source:
--   P08-A research note on explicit Horn encodings of coordinatewise conjunction functions.

import Definitions.hex_f9.hex_4d.Def_P08A_HornProjectionClassifier
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace P08A

noncomputable def SpecClausesAt {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) (j : Fin m) :
    List (HClause (GraphVar n m 0)) :=
  match spec j with
  | none => [⟨{OutputVar j}, none⟩]
  | some t =>
      t.toList.map (fun i => ⟨{OutputVar j}, some (InputVar i)⟩) ++
        [⟨t.image InputVar, some (OutputVar j)⟩]

noncomputable def SpecClauseList {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    List (HClause (GraphVar n m 0)) :=
  Finset.univ.toList.flatMap (SpecClausesAt spec)

def ClauseLiteralCount {α : Type} (c : HClause α) : Nat :=
  c.premises.card + c.conclusion.elim 0 (fun _ => 1)

end P08A


