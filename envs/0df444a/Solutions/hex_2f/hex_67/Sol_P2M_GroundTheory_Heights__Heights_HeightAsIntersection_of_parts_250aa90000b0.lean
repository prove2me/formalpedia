-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HeightAsIntersection_of_parts_250aa90000b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:38.611198+00:00
-- url     : https://prove2.me/submissions/db21144e-abd7-432b-848b-7975d7db71a4

import Mathlib
import Definitions.hex_7f.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_Height
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_cd.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PHeightRecR
import Definitions.hex_27.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssembly
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HeightRecR_proof_a841a96c8521
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
import Theorems.hex_c9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegree_full_f938816fbbe2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
namespace GroundTheory.Heights₂.Heights
namespace HeightAsIntersection
theorem _root_.solution (hV : OrbitDivVertical.Statement)
    (hF : OrbitFiniteSum.Statement) (hA : OrbitArchSum.Statement) :
    HeightAsIntersection.Statement :=
  HeightAsIntersection.proof OrbitCurve.full OrbitDegree.full (HeightRecR.proof hV hF hA)
end HeightAsIntersection
end GroundTheory.Heights₂.Heights
