-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:30.427468+00:00
-- url     : https://prove2.me/submissions/5d9a5588-2cbf-4f01-8761-8e8c3ea58df4

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
import Theorems.hex_5e.hex_38.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_full_34f05d497a92
import Theorems.hex_84.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_exists_chartMon_notMem_e87367534077
import Theorems.hex_ef.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_nonneg_e78e6ba11343
import Theorems.hex_9b.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_fsLine_27a26231cd0b
import Theorems.hex_42.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Inter_ofMetrics_fs_h_bd4ac42ff7dd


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (II : IntersectionSystem) (hII : IsIntersectionSystem II) :
    ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2] := by
  intro W hW
  obtain ⟨c, hc⟩ := exists_chartMon_notMem hW
  refine inter_nonneg (II Unit (PBlk 2)) CurveDivVertical.full (hII Unit (PBlk 2)) hW
    (Inter.isSmoothHerm_fsLine 2) (d := fun _ => 1) (fun _ => rfl) c (hc _) fun z _ => ?_
  have hfs : (fsLine 2).h z = ∏ k : Unit, Real.sqrt (∑ i, ‖z ⟨k, i⟩‖ ^ 2) ^ ((1 : Unit → ℤ) k) :=
    Inter.ofMetrics_fs_h (ι := PBlk 2) 1 z
  rw [hfs]
  simp only [Fintype.prod_unique, Pi.one_apply, zpow_one, pow_one]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖z ⟨(), i⟩‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (c ()))
end GroundTheory.Heights₂.Heights.LowerBoundFree
