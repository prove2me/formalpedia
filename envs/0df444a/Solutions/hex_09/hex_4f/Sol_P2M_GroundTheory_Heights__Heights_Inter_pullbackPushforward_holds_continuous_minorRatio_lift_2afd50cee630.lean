-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_minorRatio_lift_2afd50cee630
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:07:08.801429+00:00
-- url     : https://prove2.me/submissions/066a780e-6848-4557-88ee-b1d54c667bc2

import Mathlib
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_ef.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ContinuousMinorRatioLift
import Theorems.hex_bc.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_minorRatio_smul_fdf9a44c2dc9
import Theorems.hex_71.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_minorRatio_1c816daa1aba
import Theorems.hex_7f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuous_segre_2e05c243a544
import Theorems.hex_71.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_ne_zero_f8215c4b9aad
import Theorems.hex_79.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_continuousAt_lift_8a4bfdd90e7c
import Theorems.hex_58.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_segre_of_sameOrbit_b6140a3065b0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}
namespace GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
theorem _root_.solution [DecidableEq K'] (b : ((k : K') → ι' k) → ℂ) :
    Continuous (fun x' : R.X => minorRatio b (segre (R.lift x' x'))) := by
  refine continuous_iff_continuousAt.mpr fun x' => ?_
  have hne : segre (R.lift x' x') ≠ 0 := segre_ne_zero (R.mem x' x' (R.mem_U x')).1
  have h1 : ContinuousAt (fun x'' => minorRatio b (segre (R.lift x' x''))) x' :=
    ContinuousAt.comp (g := minorRatio b) (continuousAt_minorRatio b hne)
      (continuous_segre.continuousAt.comp (continuousAt_lift R x'))
  refine h1.congr ?_
  filter_upwards [(R.isOpen_U x').mem_nhds (R.mem_U x')] with x'' hx''
  obtain ⟨μ, hμ, hμeq⟩ := segre_of_sameOrbit (R.compat x'' x' x'' ⟨R.mem_U x'', hx''⟩)
  rw [hμeq, minorRatio_smul b _ hμ]
end GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
