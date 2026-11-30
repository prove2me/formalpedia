-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:35.252057+00:00
-- url     : https://prove2.me/submissions/8943dbb9-fd64-4041-9982-f11c169c725c

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4
import Theorems.hex_e8.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution (c : ∀ k, ι k) (e : K → ℕ) : IsMultiHomog (cmq c e) e :=
  homog_map _ (homog_cmon c e)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
