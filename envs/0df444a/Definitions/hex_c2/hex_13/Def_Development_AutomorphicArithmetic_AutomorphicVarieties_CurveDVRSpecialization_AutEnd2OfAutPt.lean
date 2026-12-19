-- Prove2me | Definitions.hex_c2.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AutEnd2OfAutPt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AutEnd2OfAutPt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:08:12.557315+00:00
-- url     : https://prove2.me/theorems/c21326b6-44e0-5f02-8f25-cff5becc323c
-- title:
--   Aut End2 Of Aut Pt
-- statement:
--   Definitions and structural lemmas for Aut End2 Of Aut Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/AutEnd2OfAutPt.lean

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_91.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RankTwoAutomorphyDescendsFromAbelianCMToRat
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_df.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNrep2
import Definitions.hex_27.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Clifford
import Definitions.hex_21.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MatGstar
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_f0.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_SubSmulMulSubSmulEqZeroOfQuadratic
import Definitions.hex_65.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsFlagOnOfEigenvectorNormalSubgroup
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
namespace UpperTheory.V.Pr.LkAut2
open Matrix
section Red
variable {O A Γ : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A] [Group Γ]
  {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ} {r : Γ →* GG 3 A}
end Red
end UpperTheory.V.Pr.LkAut2


