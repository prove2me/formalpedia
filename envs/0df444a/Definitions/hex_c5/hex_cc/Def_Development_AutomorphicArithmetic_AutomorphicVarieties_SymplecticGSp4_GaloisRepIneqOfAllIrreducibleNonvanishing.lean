-- Prove2me | Definitions.hex_c5.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GaloisRepIneqOfAllIrreducibleNonvanishing
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GaloisRepIneqOfAllIrreducibleNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:57.588166+00:00
-- url     : https://prove2.me/theorems/c5cc33bb-2c24-5a59-b0fc-396cf51a9546
-- title:
--   Galois Rep Ineq Of All Irreducible Nonvanishing
-- statement:
--   Definitions and structural lemmas for Galois Rep Ineq Of All Irreducible Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/GaloisRepIneqOfAllIrreducibleNonvanishing.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_0d.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_AGraded
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WeightAlgebraGeneratedDegreeTwo
import Definitions.hex_ae.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ASmooth
import Definitions.hex_b6.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_QuotientSaturatedSquareTorsionFree
import Definitions.hex_d4.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_FgMapMk
import Definitions.hex_67.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TorusConjugateCornerEntryEq
import Definitions.hex_c6.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLiftOfDerivationOnIdeal
import Definitions.hex_b5.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MPrime
import Definitions.hex_13.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ShaCoc
import Definitions.hex_8d.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_AVal
import Definitions.hex_a9.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_Nval
import Definitions.hex_b7.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoIrr
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_64.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtActInternal
import Definitions.hex_1a.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtExt
import Definitions.hex_60.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ConjTorus
import Definitions.hex_f7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WcompMulHomog
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section Gen
variable {O A K : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
  [Field K] [Algebra O K]
end Gen
section Pts
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
end Pts


