-- Prove2me | Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SumDivHecke
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SumDivHecke
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:43:44.288069+00:00
-- url     : https://prove2.me/theorems/efbf4d87-8574-5c0a-959f-8e12afdaca25
-- title:
--   Sum Div Hecke
-- statement:
--   Definitions and structural lemmas for Sum Div Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SumDivHecke.lean

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UnitForm
import Definitions.hex_33.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisChi
import Definitions.hex_70.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ConstSmall
import Definitions.hex_3c.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_CuspOf
import Definitions.hex_d1.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EigLift
import Definitions.hex_01.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af
open scoped MatrixGroups ModularForm
namespace UpperTheory.V.Sd
section Int
variable {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
end Int
end UpperTheory.V.Sd


