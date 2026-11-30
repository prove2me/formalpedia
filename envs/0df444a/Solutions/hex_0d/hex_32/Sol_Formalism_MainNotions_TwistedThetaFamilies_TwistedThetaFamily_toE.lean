-- Prove2me | solution 1 for Formalism.MainNotions.TwistedThetaFamilies.TwistedThetaFamily.toE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:33.510276+00:00
-- url     : https://prove2.me/submissions/3043b9bc-1780-4829-bcd7-10715b79ffc7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedThetaFamilies
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.TwistedThetaFamilies
namespace TwistedThetaFamily
theorem _root_.solution {D : D7} {C : ℝ} (h : TwistedThetaFamily D C) : GL3Theta.ConclusionE D C :=
  GL3Theta.TwistedThetaTheorem.mono (fun _ _ _ _ => trivial) h
end TwistedThetaFamily
end Formalism.MainNotions.TwistedThetaFamilies
