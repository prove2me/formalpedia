-- Prove2me | Definitions.hex_3a.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SplAdjUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SplAdjUnit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:20.884426+00:00
-- url     : https://prove2.me/theorems/3aaded8a-22a2-5545-9e10-7ac35a51f6ef
-- title:
--   Spl Adj Unit
-- statement:
--   Definitions and structural lemmas for Spl Adj Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SplAdjUnit.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_8d.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OrdFlag
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_24.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MajorantSquareBound
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
namespace UpperTheory.V.Loc
section Gen
variable {R K H : Type} [CommRing R] [CommRing K] [Group H] (f : R →+* K)
end Gen
section Fld
variable {K : Type} [Field K]
end Fld
end UpperTheory.V.Loc


