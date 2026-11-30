-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses.exists_sol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:47:42.420306+00:00
-- url     : https://prove2.me/submissions/f56ca9eb-0593-4b93-a7dc-c3a9bb437897

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_f9.hex_e0.Thm_Formalism_MainNotions_LiftingTheory_exists_sequence_of_extension
import Theorems.hex_50.hex_11.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_congrP
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0
import Theorems.hex_d8.hex_df.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P1
import Theorems.hex_18.hex_19.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_stepP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]
variable {v : AddValuation LL (WithTop ℚ)} {p : ℕ} {P : A} {U : O} {g : D →ₗ[O] D}
  {N : Submodule O D} {d : ℕ} {b : Fin d → D}
open Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
variable (H : GammaEquationHypotheses v p P U g N b)
include H
namespace Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
theorem _root_.solution (z' : D) (hz' : z' ∈ N) (c₀ : Fin d → LL) :
    ∃ c : ℕ → Fin d → LL, c 0 = c₀ ∧ ∀ R, h3P LL p P g N b (P • z') c R := by
  obtain ⟨c, hc0, hc⟩ := exists_sequence_of_extension (fun R c => h3P LL p P g N b (P • z') c R) c₀
    (fun c _ => H.P1 z' hz' c) (fun R hR c hP => H.stepP _ (H.P_N _ hz') R hR c hP)
    (fun R c c' h hP => H.congrP _ R c c' h hP)
  refine ⟨c, hc0, fun R => ?_⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact H.P0 _ (H.P_N _ hz') c
  · exact hc R hR
end Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
