-- Prove2me | Definitions.hex_62.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_ComplOddPart
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_ComplOddPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:54.546525+00:00
-- url     : https://prove2.me/theorems/6249a409-fe99-5e43-8b4c-8aac8d1998e9
-- title:
--   Compl Odd Part
-- statement:
--   Definitions and structural lemmas for Compl Odd Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/ComplOddPart.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_9b.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ThetaDiag
import Definitions.hex_2f.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_VrRange
import Definitions.hex_54.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_VrReduction
import Definitions.hex_eb.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct
section aux
variable {B N : Type} [CommRing B] [AddCommGroup N] [Module B N] (Φ : OddForm B N)
def oddPart : Submodule B Φ.Ext where
  carrier := {z | z.ev = 0}
  add_mem' := fun {x y} (hx : x.ev = 0) (hy : y.ev = 0) => show (x + y).ev = 0 by
    rw [OddForm.ev_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c x (hx : x.ev = 0) => show (c • x).ev = 0 by
    rw [OddForm.ev_smul, hx, mul_zero]
end aux


