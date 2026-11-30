-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.hAt_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:44:38.611434+00:00
-- url     : https://prove2.me/submissions/5e515ca4-a028-4664-a688-c70139d8a302

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution (X : RawChart C d I κ) {τ ρ : Type} [Finite τ] {c b : κ → MvPowerSeries τ C}
    (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0) (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    {Φ : τ → MvPowerSeries ρ C} (hΦ : ∀ s, MvPowerSeries.constantCoeff (Φ s) = 0) :
    MvPowerSeries.subst Φ (hAt X c b) =
      hAt X (fun i => MvPowerSeries.subst Φ (c i)) (fun i => MvPowerSeries.subst Φ (b i)) := by
  have hP : ∀ q, MvPowerSeries.constantCoeff (pairSubst c b q) = 0 := by
    intro q
    unfold pairSubst
    split_ifs
    · exact hc _
    · exact hb _
  unfold hAt
  rw [VP.subst_subst hP hΦ]
  congr 1
  funext q
  unfold pairSubst
  split_ifs <;> rfl
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
