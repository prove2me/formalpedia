-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.genL_alongCv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:32.510268+00:00
-- url     : https://prove2.me/submissions/446f339e-20cf-4ede-8457-2d14eb64c199

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_91.hex_80.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_genS_cc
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
theorem _root_.solution {γ : κ → PowerSeries C} (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0)
    (f : MvPowerSeries κ C) : MvPowerSeries.subst (fun i => genL κ (γ i)) f = genL κ (alongCv γ f) := by
  show _ = MvPowerSeries.subst (fun _ : Unit => genS (C := C) κ) (MvPowerSeries.subst γ f)
  rw [VP.subst_subst hγ (fun _ => genS_cc)]
  rfl
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
