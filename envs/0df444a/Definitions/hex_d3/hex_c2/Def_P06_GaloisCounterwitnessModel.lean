-- Prove2me | Definitions.hex_d3.hex_c2.Def_P06_GaloisCounterwitnessModel
-- name    : P06_GaloisCounterwitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T14:22:57.572662+00:00
-- url     : https://prove2.me/theorems/d3c26e2f-fa87-567c-a2a9-acf7edf74bf7
-- title:
--   Residual degree bounds over F₂
-- statement:
--   The per-variable residual degree bound and repair-polynomial type used by the fixed Galois-field counterwitness theorem.
-- source:
--   Specialization of the published P06_SelectedSlotF2BaseChangeCounterwitness theorem (a2609aab-83de-5562-8ef8-2ef1ad6bb8d4), with its arbitrary finite-field proof bridge restated locally; GaloisField.card supplies the fixed cardinality.

import Definitions.hex_3e.hex_12.Def_P06_SelectedSlotF2BaseChangeModel
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace P06GaloisCounterwitness
open MvPolynomial

def ResidualDegreeBound {m : ℕ} (s : ℕ)
    (r : MvPolynomial (Fin m) (ZMod 2)) : Prop :=
  ∀ j : Fin m, r.degreeOf j ≤ 2 ^ s

abbrev RepairCandidate (k m : ℕ) (K : Type*) [CommSemiring K] :=
  MvPolynomial (Fin k) (MvPolynomial (Fin k) (MvPolynomial (Fin m) K))

end P06GaloisCounterwitness


