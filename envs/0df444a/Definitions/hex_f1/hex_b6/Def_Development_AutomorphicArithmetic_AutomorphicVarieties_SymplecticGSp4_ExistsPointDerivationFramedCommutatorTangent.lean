-- Prove2me | Definitions.hex_f1.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPointDerivationFramedCommutatorTangent
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPointDerivationFramedCommutatorTangent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:28.310299+00:00
-- url     : https://prove2.me/theorems/f1b65c1b-3e59-500f-a885-59994ec940f5
-- title:
--   Exists Point Derivation Framed Commutator Tangent
-- statement:
--   Definitions and structural lemmas for Exists Point Derivation Framed Commutator Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsPointDerivationFramedCommutatorTangent.lean

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_c7.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLocalFirstOrderLifts
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section Dual
variable {O : Type} [CommRing O]
def dm (X Z : M4 O) : M4 (DualNumber O) :=
  Matrix.of fun a b => TrivSqZeroExt.inl (X a b) + TrivSqZeroExt.inr (Z a b)
variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
end Dual


