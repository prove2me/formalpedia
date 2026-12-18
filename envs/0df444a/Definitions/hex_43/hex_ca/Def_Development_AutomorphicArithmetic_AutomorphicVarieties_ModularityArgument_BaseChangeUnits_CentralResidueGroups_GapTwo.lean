-- Prove2me | Definitions.hex_43.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_GapTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_GapTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T11:57:51.636695+00:00
-- url     : https://prove2.me/theorems/43caec0b-4cf6-57ab-b2f7-fe06e671e0f1
-- title:
--   Gap Two
-- statement:
--   Definitions and structural lemmas for Gap Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/CentralResidueGroups/GapTwo.lean

import Definitions.hex_b9.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_ImagQuadraticDescentGL2
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_a9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTraceMatrixUnitsActsBySumInfinitesimalCh
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistDiscreteCsd
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_b6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FiniteInfinitePlaceProduct
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Z.Bc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end SlopeTestRemainingChoices


