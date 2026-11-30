-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_lerp_self_d37b0fb11b03
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:55.566472+00:00
-- url     : https://prove2.me/submissions/da8c9b35-b2d3-405a-88f8-5ad0390afa8e

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_98.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsBis
import Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
import Definitions.hex_14.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUniformBergmanBound
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartTaylorCover
import Definitions.hex_3a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexTaylorTwo
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Definitions.hex_d9.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_BergmanLerpSelf
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_bb.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_lerp_self___1b8f54ce5fea
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {D : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {A : FinHolAtlas D X} {L : HolLineBundle A} (W : Weight L) (t : ℝ) (dV : SmoothVolume A)
    (V : Submodule ℂ (Fin A.n → X → ℂ)) (n : ℕ) (x : X) :
    bergman (W.lerp W t) dV V n x = bergman W dV V n x := by
  simp only [bergman, sectionL2NormSq, ptNormSq, lerp_self_φ]
end GroundTheory.Heights₂.Heights.HilbertSamuel
