-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_todaV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:39.578757+00:00
-- url     : https://prove2.me/submissions/2b79de81-6407-4aa0-82c0-8bd14694dca6

import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Definitions.hex_84.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapARep
import Definitions.hex_17.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapToda
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Definitions.hex_e4.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaV
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Theorems.hex_f5.hex_b3.Thm_Formalism_FourierDecayAlt_P_CutMP_jDCapA_of_grp
import Theorems.hex_1e.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_jDAGrp_of_parts
import Theorems.hex_5f.hex_47.Thm_Formalism_FourierDecayAlt_P_CutMP_capelli_representation_holds
import Theorems.hex_32.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_capelli_invariance_criterion
import Theorems.hex_56.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_jda_capelli_toda_proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
theorem solution (hTv : JDACapTodaV) : JDCapA := by
  exact Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_grp (Formalism.FourierDecayAlt.P.CutMP.jDAGrp_of_parts (Formalism.FourierDecayAlt.P.CutMP.capelli_representation_holds) (Formalism.FourierDecayAlt.P.CutMP.capelli_invariance_criterion) (Formalism.FourierDecayAlt.P.CutMP.jda_capelli_toda_proof) (hTv))
