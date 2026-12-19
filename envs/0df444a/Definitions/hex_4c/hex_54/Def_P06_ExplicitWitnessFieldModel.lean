-- Prove2me | Definitions.hex_4c.hex_54.Def_P06_ExplicitWitnessFieldModel
-- name    : P06_ExplicitWitnessFieldModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:25:55.277104+00:00
-- url     : https://prove2.me/theorems/4c54193e-8c16-5da3-99fc-5c2b8f05429d
-- title:
--   Logarithmic-degree finite extension for repair counterwitnesses
-- statement:
--   Imports the public selected-Boolean-slot residual model and defines the binary Galois extension of degree 1+ceil(log₂(D+1)) for residual degree D.
-- source:
--   Explicit finite-field specialization of the public selected-slot base-change counterwitness.

import Definitions.hex_3e.hex_12.Def_P06_SelectedSlotF2BaseChangeModel
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace P06ExplicitWitnessField

def extensionDegree (D : Nat) : Nat := Nat.clog 2 (D + 1) + 1

abbrev WitnessField (D : Nat) := GaloisField 2 (extensionDegree D)

end P06ExplicitWitnessField


