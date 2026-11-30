-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.phi_zero_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:24:28.161129+00:00
-- url     : https://prove2.me/submissions/f99a7623-9453-416a-bd97-9efa76ef1929

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_55.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatNormBound
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Theorems.hex_97.hex_7a.Thm_Formalism_FourierDecayAlt_P_phi_zero_support
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open MeasureTheory Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.PhiZeroOfParts := by
  intro hSec hSm hCells Wp Wq _ _ _ _ _ _ P p F hF
  obtain ⟨μ0, μ0', c, hμ0, hμ0', hV⟩ := hCells Wp Wq P p
  obtain ⟨sec, hsec⟩ := hSec P.k P.r Wp Wq p.T.base p.ν' p.m₀ p.hF
  have hsupp := phi_zero_support P.k P.r Wp Wq p.T.base p.ν' p.m₀ μ0 μ0' sec F hμ0 hμ0' hsec hF
  refine ⟨c • PBI.phi0 p.T.base μ0 μ0' sec F, ?_, ?_, ?_, ?_⟩
  · exact (hSm P.k P.r Wp Wq p.T.base p.ν' p.m₀ μ0 μ0' sec F p.hF hμ0 hμ0' hsec hF).const_smul c
  · exact hsupp.1.mono (Function.support_const_smul_subset c _)
  · intro Z hZ
    exact hsupp.2 Z (closure_mono (Function.support_const_smul_subset c _) hZ)
  · intro a σ d ha hd
    exact hV sec hsec F hF a σ d ha hd
end Formalism.FourierDecayAlt.P
