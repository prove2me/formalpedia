-- Prove2me | solution 1 for PositivityTheory.ThKCT.thetaUniq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:29.206683+00:00
-- url     : https://prove2.me/submissions/5468a454-06a8-42a3-976c-30a64294888f

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalar
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Theorems.hex_df.hex_42.Thm_PositivityTheory_ThKCT_std_ne_one
import Theorems.hex_c6.hex_c4.Thm_GlobalTheory_CompanionTheory_ThetaUniq_theta_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKCT
theorem _root_.solution : ThetaUniq := by
  intro F _ _ κ _ ψ hψ l hl hinv
  exact GlobalTheory.CompanionTheory.ThetaUniq.theta_unique F κ ψ hψ.1 (std_ne_one hψ) hψ.2.1 l hl (fun w Φ hΦ => hinv w.1 w.2 Φ hΦ)
end PositivityTheory.ThKCT
