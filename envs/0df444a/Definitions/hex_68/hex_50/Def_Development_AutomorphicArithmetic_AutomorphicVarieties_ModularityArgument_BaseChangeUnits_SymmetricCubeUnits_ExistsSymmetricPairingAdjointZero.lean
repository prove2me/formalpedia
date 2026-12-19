-- Prove2me | Definitions.hex_68.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_ExistsSymmetricPairingAdjointZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_ExistsSymmetricPairingAdjointZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T16:13:56.424647+00:00
-- url     : https://prove2.me/theorems/6850861f-cfbd-578a-b2b7-7dc7575e8fee
-- title:
--   Exists Symmetric Pairing Adjoint Zero
-- statement:
--   Definitions and structural lemmas for Exists Symmetric Pairing Adjoint Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/SymmetricCubeUnits/ExistsSymmetricPairingAdjointZero.lean

import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
import Definitions.hex_71.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_NormOneOfFin
import Definitions.hex_02.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Ad0IrrMulVec
import Definitions.hex_32.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_QuadraticCharpolyCoeffDifference
import Definitions.hex_fb.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ShapeFacts
import Definitions.hex_92.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ResFacts
import Definitions.hex_36.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FrobDual
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Published
open scoped Matrix
namespace UpperTheory.V.Sd
section CongLemmas
variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
end CongLemmas
section Gal
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
end Gal
section Shape
variable {l : ℕ} [Fact l.Prime] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end Shape
end UpperTheory.V.Sd


