-- Prove2me | solution 1 for UpperTheory.V.Z.Int.slopeAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T03:45:46.01866+00:00
-- url     : https://prove2.me/submissions/3d5ff8bd-9c14-44b3-945a-6a7de3fdf39b

import Definitions.hex_01.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeCsd
import Definitions.hex_5e.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeGood
import Definitions.hex_59.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAllOf
import Definitions.hex_2e.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IntK
import Definitions.hex_19.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAll
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_7b.hex_13.Thm_UpperTheory_V_Z_Int_slopeAllOf
import Theorems.hex_35.hex_54.Thm_UpperTheory_V_Z_Int_slopeCsd
import Theorems.hex_93.hex_cf.Thm_UpperTheory_V_Z_Int_slopeGood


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
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Int
namespace UpperTheory.V.Z.Int
theorem _root_.solution (hL : GlobalTheory.GalCut.QuadLift) (hD : GlobalTheory.Cong.DescOffT) : SlopeAll := slopeAllOf hL (slopeGood (slopeCsd hD))
end UpperTheory.V.Z.Int
