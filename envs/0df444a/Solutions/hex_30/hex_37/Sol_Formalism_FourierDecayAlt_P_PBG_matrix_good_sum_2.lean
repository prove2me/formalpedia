-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBG.matrix_good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:28.664072+00:00
-- url     : https://prove2.me/submissions/163cbf1d-82d0-46a6-927f-32cee9e0426e

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_f1.hex_80.Thm_Formalism_FourierDecayAlt_P_PBG_opG_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {ι : Type*} (s : Finset ι) (M : ι → Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V))) (h : ∀ i ∈ s, SlopeTestChoicesGrowth (M i)) :
    SlopeTestChoicesGrowth (∑ i ∈ s, M i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact opG_sum _ _ fun i hi => h i hi a b
end Formalism.FourierDecayAlt.P.PBG
