-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.frame_change_compatibility_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:00:27.408933+00:00
-- url     : https://prove2.me/submissions/56660acb-04da-48cc-8db1-860a372ff340

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Theorems.hex_84.hex_71.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_evD_xd
import Theorems.hex_c8.hex_a5.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_evD_yMat
import Theorems.hex_0f.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Ent_map_hvE
import Theorems.hex_2b.hex_f6.Thm_Formalism_L2_PairingIndexBounds_Ent_map_hvO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : XC := by
  intro p _ X Kc _ _ j b x d0
  unfold tgtD tgtN
  split_ifs with ho
  · rw [map_hvO, PairingSeriesCoefficients.evD_yMat, ← RingHom.coe_coe (rename (emX X (j + 1) b)), map_hvO]
    congr 1
    funext b' i
    rw [PairingSeriesCoefficients.evD_xd, RingHom.coe_coe, rename_C]
  · rw [map_hvE, PairingSeriesCoefficients.evD_yMat, ← RingHom.coe_coe (rename (emX X (j + 1) b)), map_hvE]
    congr 1
    funext b' i
    rw [PairingSeriesCoefficients.evD_xd, RingHom.coe_coe, rename_C]
end Formalism.L2.PairingIndexBounds.Ent
