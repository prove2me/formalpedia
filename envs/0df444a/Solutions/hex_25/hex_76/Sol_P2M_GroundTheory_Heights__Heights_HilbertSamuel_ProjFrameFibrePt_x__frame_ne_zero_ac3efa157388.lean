-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__frame_ne_zero_ac3efa157388
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:56:47.338246+00:00
-- url     : https://prove2.me/submissions/6fde6986-10cd-4851-a2f2-d7260c288adc

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_64.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_frame_ne_zero_70c72ecfdcd8
import Theorems.hex_a4.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_genFibre_x__ne_zero_3bf9e941f330


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
theorem _root_.solution (hF : IsProjFrame x e) : G.x' (aV D (e 0).2) ≠ 0 :=
  ProjFrameGraph.genFibre_x'_ne_zero G (e 0).2 (ProjFrameGraph.frame_ne_zero hF 0)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
