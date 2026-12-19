-- Prove2me | Definitions.hex_26.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CRealEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CRealEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T18:02:46.036511+00:00
-- url     : https://prove2.me/theorems/2649ad13-e4b8-56ed-9320-023c335ba5e4
-- title:
--   CReal Ex
-- statement:
--   Definitions and structural lemmas for CReal Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CRealEx.lean

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_09.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionGaloisEquivariance
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionDecompositionGroups
import Definitions.hex_5e.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionLambdaCharacters
import Definitions.hex_1e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionProjection
import Definitions.hex_1e.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionKernel
import Definitions.hex_c5.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionLevelKernel
import Definitions.hex_d0.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionResidual
import Definitions.hex_e3.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ResidualOkOfLocalCharsRestrict
import Definitions.hex_35.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteFieldEnoughRootsOfUnity
import Definitions.hex_34.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MuNone
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_65.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_NontrivTr
import Definitions.hex_01.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SpaceEx
import Definitions.hex_fd.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ResidualDiagonalDeterminantIsPolar
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
  UpperTheory.V.Pr UpperTheory.V
open scoped Pointwise
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O]
  {η : G ℚ Ω →* ℤˣ} {Ψ : G ℚ Ω →* Oˣ} {σ g₁ : G ℚ Ω} {B : ValuationSubring Ω} {M : ℕ}
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra L Ω] [IsAlgClosure L Ω] {Φ : Fr.Frame l (ResidueField O)}
end


