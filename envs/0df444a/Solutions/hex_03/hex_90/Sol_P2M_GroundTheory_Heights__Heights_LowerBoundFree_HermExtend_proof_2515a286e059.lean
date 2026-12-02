-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proof_2515a286e059
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:32.218154+00:00
-- url     : https://prove2.me/submissions/452ced02-3b74-451a-b2ed-14b01eb0f551

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_c4.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_smul_16fa7855773c
import Theorems.hex_3e.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
import Theorems.hex_2c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_refNorm_c009ca5968a6
import Theorems.hex_33.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace HermExtend
theorem _root_.solution : HermExtend.Statement := by
  intro K _ ι _ P a F hP hpos hF hS
  obtain ⟨g, hg, hgz⟩ := HermExtend.exists_smooth_descend hP hpos hF hS
  refine ⟨{ a := a, h := fun z => refNorm a z * Real.exp (g (HermExtend.proj z)),
            pos := fun z hz => mul_pos (refNorm_pos a hz) (Real.exp_pos _),
            smul := fun c z hc => ?_ }, rfl, ?_, fun z hz => ?_⟩
  · show refNorm a (torusSmul c z) * Real.exp (g (HermExtend.proj (torusSmul c z))) = _
    rw [refNorm_smul, HermExtend.proj_smul c hc]
    ring
  · exact (HermExtend.contDiffOn_refNorm a).mul (hg.comp_contDiffOn HermExtend.contDiffOn_proj).exp
  · show refNorm a z * Real.exp (g (HermExtend.proj z)) = F z
    rw [hgz z hz, HermExtend.logRatio,
      Real.exp_log (div_pos (hpos z hz) (refNorm_pos a hz.1))]
    field_simp [(refNorm_pos a hz.1).ne']
end HermExtend
end GroundTheory.Heights₂.Heights.LowerBoundFree
