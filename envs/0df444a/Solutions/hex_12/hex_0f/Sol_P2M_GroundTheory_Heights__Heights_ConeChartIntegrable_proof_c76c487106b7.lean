-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeChartIntegrable_proof_c76c487106b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:42:12.272246+00:00
-- url     : https://prove2.me/submissions/89498d21-0c91-4234-a084-2c298f4042ea

import Mathlib
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeChartIntegrable
import Theorems.hex_a2.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_coneBall_subset_4de864f7fc5d
import Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
import Theorems.hex_ad.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_hausdorffMeasure_zero_f06309d68909
import Theorems.hex_c5.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open ConeIntegralComponents
namespace GroundTheory.Heights₂.Heights
namespace ConeChartIntegrable
theorem _root_.solution (hEx : ChowFormExists.Statement)
    (hBC : ChowFormBaseChange.Statement) (hInt : ConeFsLogIntegrable.Statement) :
    ConeChartIntegrable.Statement := by
  intro n e h P u hP hu
  classical
  set S := (fundCycle (complexFibreIdeal P)).support with hS
  set μ := Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ) (X := EuclideanSpace ℂ (Fin n)) with hμ
  obtain ⟨g, hg⟩ := exists_chowForm_components hEx hBC hP
  have h0 : IntegrableOn (fun y => fsLog h u (h.pointOf y)) ({0} : Set (EuclideanSpace ℂ (Fin n))) μ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.2 (hausdorffMeasure_zero e)]
    exact integrable_zero_measure
  have hW : IntegrableOn (fun y => fsLog h u (h.pointOf y)) (⋃ W ∈ S, coneBall h W) μ :=
    integrableOn_finset_iUnion.2 fun W hW => hInt n e h W (g W) u (hg W hW).1 (hg W hW).2 (hu W hW)
  exact (h0.union hW).mono_set (coneBall_subset h (complexFibreIdeal_isRadical hP))
end ConeChartIntegrable
end GroundTheory.Heights₂.Heights
