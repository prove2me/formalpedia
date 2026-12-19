-- Prove2me | Definitions.hex_31.hex_94.Def_P06_BitVectorWitnessModel
-- name    : P06_BitVectorWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:31:45.540508+00:00
-- url     : https://prove2.me/theorems/3194d407-f732-5de7-afe0-a5847954c429
-- title:
--   Binary coordinates for selected-slot field counterwitnesses
-- statement:
--   Defines a basis of the previously published binary witness field and decodes one Fin 2 coordinate for each basis element. The basis is chosen noncomputably.
-- source:
--   Finite-basis encoding of the public explicit-field selected-slot counterwitness.

import Definitions.hex_4c.hex_54.Def_P06_ExplicitWitnessFieldModel

set_option autoImplicit false
noncomputable section

namespace P06BitVectorWitness
open P06ExplicitWitnessField

def witnessBasis (D : Nat) :
    Module.Basis (Fin (extensionDegree D)) (ZMod 2) (WitnessField D) :=
  Module.finBasisOfFinrankEq (ZMod 2) (WitnessField D)
    (GaloisField.finrank 2 (by simp [extensionDegree]))

def decodeBits (D : Nat) (bits : Fin (extensionDegree D) → Fin 2) : WitnessField D :=
  (witnessBasis D).equivFun.symm (fun i => ZMod.finEquiv 2 (bits i))

end P06BitVectorWitness


