-- Prove2me | solution 1 for Formalism.IndefR.ModelConjugation.model_lam_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:12:58.58643+00:00
-- url     : https://prove2.me/submissions/48c8c363-cf32-47bd-b466-db29c7ff6248

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_b4.hex_84.Thm_Formalism_IndefR_ModelConjugation_isEnum_unique
import Theorems.hex_59.hex_89.Thm_Formalism_IndefR_ModelConjugation_rank_zeroth_component_eq
import Theorems.hex_2b.hex_f2.Thm_Formalism_IndefR_ModelConjugation_isEnum_parB_rec
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution (D : D7) (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0)) (τ : D.what₂.Tau) :
    (∀ a : Fin (D.sp.Y 0).rank, M.lam τ a = -((lamAt (D.hc τ) ((D.sp.Y 0).rank - 1 - a) : ℚ) : ℝ)) ∧
      ∀ a : Fin (D.sp.Y 0).rank, M.ε τ a = sgA D.R ((D.sp.Y 0).rank - 1 - a) := by
  obtain ⟨h1, h2⟩ := isEnum_unique (M.enum τ) (isEnum_parB_rec D τ _ (rank_zeroth_component_eq D))
  exact ⟨fun a => congrFun h1 a, fun a => congrFun h2 a⟩
end Formalism.IndefR.ModelConjugation
