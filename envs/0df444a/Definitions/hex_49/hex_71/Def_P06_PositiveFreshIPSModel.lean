-- Prove2me | Definitions.hex_49.hex_71.Def_P06_PositiveFreshIPSModel
-- name    : P06_PositiveFreshIPSModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:39:17.572035+00:00
-- url     : https://prove2.me/theorems/497115d3-f951-545b-99fd-50c432c86c14
-- title:
--   Positive fresh-covered clause sources for IPS
-- statement:
--   A positive CNF clause is represented by its F₂ falsity polynomial, the product of 1−X over its listed variables; every added clause is required to contain a fresh variable.
-- source:
--   Prove direct clause-polynomial restriction and apply the public general inert-source IPS degree theorem.

import Definitions.hex_20.hex_e4.Def_P06_InertPaddingModel

noncomputable section
namespace PositivePaddingIPS
open InertIPS
def clausePoly {Old Fresh : Type*} (clause : List (Sum Old Fresh)) : Poly (Sum Old Fresh) :=
  (clause.map fun x => 1 - MvPolynomial.X x).prod

def FreshCovered {Old Fresh : Type*} (clauses : List (List (Sum Old Fresh))) : Prop :=
  ∀ clause ∈ clauses, ∃ fresh, Sum.inr fresh ∈ clause


end PositivePaddingIPS


