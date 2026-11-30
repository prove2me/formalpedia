-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.stmtEF_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:20:23.81613+00:00
-- url     : https://prove2.me/submissions/85d51a0b-4cfd-448c-8a87-c2c753a01108

import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Definitions.hex_2b.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_RemainingPrimesOfAdmitted
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Theorems.hex_83.hex_13.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_restComp_proved
import Theorems.hex_6f.hex_c8.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_restSz_proved
import Theorems.hex_4b.hex_6d.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_stmtEF_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilyClosedForm Fm :=
  stmtEF_of_rest restComp_proved (by norm_num) restSz_proved Fm
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
