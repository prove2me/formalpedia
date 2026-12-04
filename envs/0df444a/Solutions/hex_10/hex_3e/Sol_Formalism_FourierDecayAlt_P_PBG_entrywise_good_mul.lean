-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.entrywise_good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:15.692538+00:00
-- url     : https://prove2.me/submissions/363fc96e-dafd-4703-94ff-ce4a817eec26

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_7b.hex_d2.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_mul
import Theorems.hex_30.hex_37.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_sum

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
theorem _root_.solution {M N : Wd.M2 (Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V)))} (hM : EntrywiseGood M) (hN : EntrywiseGood N) : EntrywiseGood (M * N) := by
  intro p q
  rw [Matrix.mul_apply]
  exact matrix_good_sum _ _ fun r _ => matrix_good_mul (hM p r) (hN r q)
end Formalism.FourierDecayAlt.P.PBG
