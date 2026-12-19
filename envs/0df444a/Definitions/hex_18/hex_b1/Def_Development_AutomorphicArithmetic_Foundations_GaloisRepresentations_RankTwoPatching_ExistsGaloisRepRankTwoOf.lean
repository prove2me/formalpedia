-- Prove2me | Definitions.hex_18.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RankTwoPatching_ExistsGaloisRepRankTwoOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RankTwoPatching_ExistsGaloisRepRankTwoOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:57:50.469637+00:00
-- url     : https://prove2.me/theorems/18b19458-97b9-5599-9830-4e088628d7b5
-- title:
--   Exists Galois Rep Rank Two Of
-- statement:
--   Definitions and structural lemmas for Exists Galois Rep Rank Two Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RankTwoPatching/ExistsGaloisRepRankTwoOf.lean

import Definitions.hex_6a.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SolvableEquivalenceOfBaseChange
import Definitions.hex_00.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PolarizedOfCyclicConjugates
import Definitions.hex_2f.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_DualBaseChangeOfFrobeniusChar
import Definitions.hex_87.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConjugatesAgree
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SatakePolarizationOfCuspidalTransfer
import Definitions.hex_48.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealOld
import Definitions.hex_0f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsGalRepOfOfIso
import Definitions.hex_72.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RankTwoPatching_GaloisRepExistsTotallyRealGL2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory.Zero.LLC UpperTheory.V.Z.Win
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.SV
end UpperTheory.Gal.SV


