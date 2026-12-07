-- Prove2me | Definitions.hex_f0.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_SubSmulMulSubSmulEqZeroOfQuadratic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_SubSmulMulSubSmulEqZeroOfQuadratic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:47.109919+00:00
-- url     : https://prove2.me/theorems/f00a7a77-0a9e-55f9-8d9c-64b0fde011a7
-- title:
--   Sub Smul Mul Sub Smul Eq Zero Of Quadratic
-- statement:
--   Definitions and structural lemmas for Sub Smul Mul Sub Smul Eq Zero Of Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/SubSmulMulSubSmulEqZeroOfQuadratic.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.U3.EtaMu
def Fx {Ω : Type} [Field Ω] (s : Ω →+* Ω) (a : ℤ) : Prop := ∀ δ : Ω, δ ^ 2 = (a : Ω) → s δ = δ
section
variable {Ω : Type} [Field Ω] {s : Ω →+* Ω}
variable {M : ℕ}
end
end UpperTheory.V.U3.EtaMu


