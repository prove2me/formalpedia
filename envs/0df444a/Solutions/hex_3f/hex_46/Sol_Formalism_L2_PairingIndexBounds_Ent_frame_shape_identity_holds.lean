-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.frame_shape_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:11.220025+00:00
-- url     : https://prove2.me/submissions/813dc901-983b-4294-bbaf-62780810adbb

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Theorems.hex_77.hex_5e.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c1
import Theorems.hex_66.hex_0e.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c2
import Theorems.hex_bc.hex_83.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c3
import Theorems.hex_f2.hex_23.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c4
import Theorems.hex_95.hex_31.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c56
import Theorems.hex_16.hex_03.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c7
import Theorems.hex_48.hex_b8.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c8
import Theorems.hex_4f.hex_fc.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c9
import Theorems.hex_6b.hex_3f.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_c10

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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open FrameShapeLemmas
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : XShape := by
  intro p _ X j b
  exact ⟨c1 X j b, c2 X j b, fun n => c3 X j n b, fun n t => c4 X j n b t, c56 X j _ le_rfl (NN_le X j) b,
    c56 X j _ (NN_le X j) le_rfl b, c7 X j b, c8 X j b, c9 X j b, c10 X j b⟩
end Formalism.L2.PairingIndexBounds.Ent
