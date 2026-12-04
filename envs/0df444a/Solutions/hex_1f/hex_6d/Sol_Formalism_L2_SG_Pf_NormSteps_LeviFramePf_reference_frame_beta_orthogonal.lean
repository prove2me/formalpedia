-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.reference_frame_beta_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:38:42.465763+00:00
-- url     : https://prove2.me/submissions/b0d99135-6457-433f-9a81-bed264aab909

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (k : (Fin D.R.rS ⊕ Fin D.R.rS) ⊕ Unit) (j : Fin D.R.k) :
    ZMod' X.B.I X.B.g (hA X.B.I (referenceFrameFamily X k) (X.bw j)) ∧ ZMod' X.B.I X.B.g (hA X.B.I (referenceFrameFamily X k) (X.bwd j)) := by
  rcases k with (a | a) | ⟨⟩
  exacts [⟨((X.weightVectorsIntegral j).2.2 a).1, ((X.weightVectorsIntegral j).2.2 a).2.2.1⟩,
    ⟨((X.weightVectorsIntegral j).2.2 a).2.1, ((X.weightVectorsIntegral j).2.2 a).2.2.2⟩, ⟨(X.weightVectorsIntegral j).1, (X.weightVectorsIntegral j).2.1⟩]
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
