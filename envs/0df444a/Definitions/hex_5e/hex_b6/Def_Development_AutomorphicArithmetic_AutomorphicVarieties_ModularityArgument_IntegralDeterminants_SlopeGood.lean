-- Prove2me | Definitions.hex_5e.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeGood
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeGood
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:46:23.963743+00:00
-- url     : https://prove2.me/theorems/5eb60d7f-a93f-527f-9f9a-b4a11a11a7fb
-- title:
--   Slope Good
-- statement:
--   Definitions and structural lemmas for Slope Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/IntegralDeterminants/SlopeGood.lean

import Definitions.hex_3d.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_PlaceConjAlt
import Definitions.hex_3c.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_CharVal
import Definitions.hex_92.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_ProdNorm
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_8a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodConjSelfDualTwistSplitUnramifiedStatement
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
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
namespace UpperTheory.V.Z.Int
end UpperTheory.V.Z.Int


