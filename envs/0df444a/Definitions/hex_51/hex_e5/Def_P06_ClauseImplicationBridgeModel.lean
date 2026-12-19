-- Prove2me | Definitions.hex_51.hex_e5.Def_P06_ClauseImplicationBridgeModel
-- name    : P06_ClauseImplicationBridgeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:45:08.573026+00:00
-- url     : https://prove2.me/theorems/51e52079-a511-5fdb-bc77-5c79bc074c9a
-- title:
--   Binary CNF implication edges and clause realization
-- statement:
--   Defines reverse-complement of literals and clause-induced implication edges over the public balanced-implication polynomial model.
-- source:
--   Recovered and Lean-checked local P06 clause-to-implication bridge over the public balanced-path algebraic model.

import Definitions.hex_f9.hex_6f.Def_Def_BalancedImplicationsLinearMass

noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass

def oppositeLiteral {n : ℕ} (l : Literal n) : Literal n := (l.1, !l.2)

/-- A clause-induced implication, retaining unit edges as implications from a
literal's complement to that literal. -/
def ClauseImplication {n m : ℕ} (f : CNF n m)
    (s t : Literal n) : Prop :=
  ∃ j : Fin m,
    (f j = {t} ∧ s = oppositeLiteral t) ∨
    f j = {oppositeLiteral s, t}

end BalancedImplicationsLinearMass


