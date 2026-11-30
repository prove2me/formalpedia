-- Prove2me | solution 1 for P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:17:15.711331+00:00
-- url     : https://prove2.me/submissions/b91798d5-f4c9-4bfc-9f6e-9873ff4a46ca

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology
namespace PositivityTheory.SA
theorem _root_.solution {K R m n : Type} [CommRing K] [CommRing R] (ι : K →+* R) (a : K) (A : Matrix m n K) :
    (a • A).map ι = ι a • A.map ι := Matrix.ext fun _ _ => map_mul ι _ _
end PositivityTheory.SA
