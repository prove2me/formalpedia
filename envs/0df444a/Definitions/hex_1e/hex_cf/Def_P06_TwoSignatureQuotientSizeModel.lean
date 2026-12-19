-- Prove2me | Definitions.hex_1e.hex_cf.Def_P06_TwoSignatureQuotientSizeModel
-- name    : P06_TwoSignatureQuotientSizeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:10:34.494383+00:00
-- url     : https://prove2.me/theorems/1ecf474b-0ae9-5cb7-ac58-238233eaf4dd
-- title:
--   Two-signature quotient size and IPS statement
-- statement:
--   The previously published explicit two-signature quotient and compact IPS statement, paired with an explicit bound on the number of quotient clause occurrences.
-- source:
--   Count filtered finite unary and ordered pair class indices and combine with the published quotient IPS theorem.

import Definitions.hex_a2.hex_55.Def_P06_TwoSignatureCompactQuotientModel

namespace ExplicitSignatureQuotient

universe u v

def SizeAndIPSStatement : Prop :=
  Statement.{u,v} ∧
  ∀ {V : Type u} {I : Type v} [Fintype I]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool),
    (quotientFormula h wide code).length ≤
      2 * Fintype.card I + 4 * Fintype.card I * Fintype.card I

end ExplicitSignatureQuotient


