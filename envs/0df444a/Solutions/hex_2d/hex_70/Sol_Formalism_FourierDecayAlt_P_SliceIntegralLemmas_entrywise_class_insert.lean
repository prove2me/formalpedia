-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.entrywise_class_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:08.773906+00:00
-- url     : https://prove2.me/submissions/b11c90a3-73b9-45c2-bd68-db449d6c3103

import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Theorems.hex_ac.hex_e8.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_mul
import Theorems.hex_47.hex_2c.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_sum
import Theorems.hex_fb.hex_ee.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_unit_matrix
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_f7.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBH_M2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (hℓ : Continuous ℓ) (a : S) {M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Q.Pr (V1 E)))} (hM : ∀ i j, EntrywiseClass μ ℓ (M i j)) :
    EntrywiseClass μ ℓ (Wd.ins a M) := by
  unfold Wd.ins
  exact entrywise_class_sum hℓ _ _ fun i _ => entrywise_class_sum hℓ _ _ fun j _ => entrywise_class_mul hℓ (entrywise_class_unit_matrix a i j) (hM i j)
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
