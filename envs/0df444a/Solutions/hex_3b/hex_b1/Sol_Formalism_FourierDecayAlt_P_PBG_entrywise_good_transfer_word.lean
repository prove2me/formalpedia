-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.entrywise_good_transfer_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:05:42.614894+00:00
-- url     : https://prove2.me/submissions/c63323ca-bdb9-4d60-adb9-6c4f0f57efe4

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_06.hex_15.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_diagonal
import Theorems.hex_10.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBG_entrywise_good_mul
import Theorems.hex_ef.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBG_entrywise_good_scalar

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
theorem _root_.solution (QQ : ℂ → Wd.M2 (D.Op (B.Mat k ρ → V))) (hQ : ∀ Y p q, OpG (QQ Y p q)) :
    ∀ (w : List (Wd.Letter ℂ S)) (Y : ℂ), EntrywiseGood (D.TTop QQ w Y)
  | [], Y => fun p q => by
      unfold D.TTop
      rw [Matrix.map_apply]
      exact matrix_good_diagonal _ (hQ Y p q)
  | l :: w, Y => by
      unfold D.TTop
      split_ifs
      · exact entrywise_good_mul (solution QQ hQ w Y) (entrywise_good_scalar _)
      · exact entrywise_good_mul (entrywise_good_scalar _) (solution QQ hQ w Y)
end Formalism.FourierDecayAlt.P.PBG
