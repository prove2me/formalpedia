-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.thmAJet7_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T03:26:33.899614+00:00
-- url     : https://prove2.me/submissions/4c5b0173-b87e-42c6-af53-5107aa7ca5b1

import Definitions.hex_33.hex_f5.Def_Formalism_GaussJetBounds_OneLetterGaussJets_StatementA
import Definitions.hex_ef.hex_3e.Def_Formalism_GaussJetBounds_OneLetterGaussJets_StatementJ
import Definitions.hex_91.hex_38.Def_Formalism_GaussJetBounds_GaussJetProofs_TheoremAOneMonomialLogLoss
import Definitions.hex_44.hex_65.Def_Formalism_GaussJetBounds_OneLetterGaussJets_OneLetterGaussProofs_TheoremAMonomialOfLemmas
import Theorems.hex_5a.hex_f4.Thm_Formalism_DworkPowerSeriesWeights_OddLevelGainBounds_theorem_A_monomial_of_lemmas
import Theorems.hex_03.hex_4d.Thm_Formalism_DworkPowerSeriesWeights_frame_pure_weight
import Theorems.hex_0d.hex_54.Thm_Formalism_DworkPowerSeriesWeights_lemmaS
import Theorems.hex_34.hex_a1.Thm_Formalism_DworkPowerSeriesWeights_lemma_R_log_loss
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds
open Formalism.IncomingBounds
namespace Formalism.DworkPowerSeriesWeights.OddLevelGainBounds
theorem _root_.solution (hA : ThmAAssembly7) : ThmAJet7.{u} :=
  theorem_A_monomial_of_lemmas lemmaS.{u} lemma_R_log_loss.{u, 0} hA frame_pure_weight.{u}
end Formalism.DworkPowerSeriesWeights.OddLevelGainBounds
