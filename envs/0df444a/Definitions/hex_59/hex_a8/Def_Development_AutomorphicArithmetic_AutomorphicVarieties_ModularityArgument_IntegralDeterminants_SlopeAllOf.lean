-- Prove2me | Definitions.hex_59.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAllOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAllOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T01:59:48.292575+00:00
-- url     : https://prove2.me/theorems/59a87282-0910-5779-bd9f-6f897726e7f9
-- title:
--   Slope All Of
-- statement:
--   Definitions and structural lemmas for Slope All Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/IntegralDeterminants/SlopeAllOf.lean

import Definitions.hex_3d.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_PlaceConjAlt
import Definitions.hex_92.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_ProdNorm
import Definitions.hex_d3.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_IntCrit
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_6b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandKazhdanDualOfTwoHyps
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetShalikaRigidityHolds
import Definitions.hex_e5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfiniteQuadraticCMGoodBaseChangeSplitStatement
import Definitions.hex_22.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PolarizedPairBaseChangePolarizedSameWeightStatement
import Definitions.hex_4e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPlaceCompletionIsoImports
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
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
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.GalOfCusp UpperTheory.V.Af
open scoped Classical
open scoped WithZero
namespace UpperTheory.V.Z.Int
end UpperTheory.V.Z.Int


