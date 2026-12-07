-- Prove2me | Definitions.hex_00.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:35:11.907004+00:00
-- url     : https://prove2.me/theorems/0075d8e1-c4a9-5b94-8220-efcc5caef4a9
-- title:
--   Tan Glob
-- statement:
--   Definitions and structural lemmas for Tan Glob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TanGlob.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpWApply
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_3a.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_Minkowski
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal
section Coc
variable {H K : Type} [Group H] [Field K] (θ : H →* K) (z : H → K) (hz : ∀ g h, z (g * h) = z g + θ g * z h)
include hz
end Coc
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
variable {l : ℕ} [Fact l.Prime] {c : Coef l}
noncomputable def zOf (D : Raw Ω c) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (g : G ℚ Ω) : M4 c.O :=
  Matrix.of fun i j => (r' g i j).snd * (D.ps j g⁻¹ : c.O)
end UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal


