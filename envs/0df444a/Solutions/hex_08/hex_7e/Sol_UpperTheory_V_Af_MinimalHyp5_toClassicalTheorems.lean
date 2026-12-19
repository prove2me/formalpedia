-- Prove2me | solution 1 for UpperTheory.V.Af.MinimalHyp5.toClassicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:15:51.446513+00:00
-- url     : https://prove2.me/submissions/df2eaca0-2a02-472e-8021-3cc12c93ccd8

import Definitions.hex_0a.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp2
import Definitions.hex_e4.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBCwOfQuadBC0
import Definitions.hex_83.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_StrongMultOneReal
import Definitions.hex_a5.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_ClozelCohC
import Definitions.hex_ef.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp5
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_38.hex_17.Thm_UpperTheory_V_Af_admissibleReal
import Theorems.hex_e3.hex_62.Thm_UpperTheory_V_Af_clozelCohC
import Theorems.hex_3e.hex_b5.Thm_UpperTheory_V_Af_cuspSemisimpleReal
import Theorems.hex_22.hex_90.Thm_UpperTheory_V_Af_gelfandKazhdanReal
import Theorems.hex_fa.hex_50.Thm_UpperTheory_V_Af_newformRepOf
import Theorems.hex_04.hex_d7.Thm_UpperTheory_V_Af_strongMultOneReal
import Theorems.hex_fd.hex_8d.Thm_UpperTheory_V_Br_quadBC0_of_cyclic
import Theorems.hex_bd.hex_eb.Thm_UpperTheory_V_Z_Bc_galoisRepRankTwoReal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af
open UpperTheory.V.Published
namespace UpperTheory.V.Af
namespace MinimalHyp5
theorem _root_.solution (h : MinimalHyp5) : Hypotheses₂ :=
  { litN := h.litN, cohC := clozelCohC h.litN, conjC := h.conjC, borelC := h.borelC,
    galR := Z.Bc.galoisRepRankTwoReal_of h.galR, smoR := strongMultOneReal, gkR := gelfandKazhdanReal strongMultOneReal, admR := admissibleReal,
    bc := Br.quadBC0_of_cyclic h.litN.aut.art strongMultOneReal h.cyc,
    newform := newformRepOf cuspSemisimpleReal admissibleReal }
end MinimalHyp5
end UpperTheory.V.Af
