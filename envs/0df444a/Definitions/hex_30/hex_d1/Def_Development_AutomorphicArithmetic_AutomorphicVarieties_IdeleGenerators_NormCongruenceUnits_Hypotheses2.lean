-- Prove2me | Definitions.hex_30.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_NormCongruenceUnits_Hypotheses2
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_NormCongruenceUnits_Hypotheses2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:28:32.309541+00:00
-- url     : https://prove2.me/theorems/30d176ce-bbbb-5ab6-87d7-df015422d980
-- title:
--   Hypotheses2
-- statement:
--   Definitions and structural lemmas for Hypotheses2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/NormCongruenceUnits/Hypotheses2.lean

import Definitions.hex_1d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_LiftC
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_7a.hex_3a.Thm_Formalism_L2_G_Pend_adj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1b.hex_4f.Thm_Formalism_L2_SG_Pf_BunEx_Unip_adj
import Theorems.hex_cd.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_adj
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Sd
structure HypothesesN : Prop where
  af : Af.Hypotheses₂
  eg : PropEG
  adj : Published.AdjointLift
  bc : Z.Bc.LiftC
end UpperTheory.V.Sd


