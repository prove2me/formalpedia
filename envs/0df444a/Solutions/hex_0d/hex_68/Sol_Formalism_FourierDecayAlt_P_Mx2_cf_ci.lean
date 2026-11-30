-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx2.cf_ci
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:40:52.722982+00:00
-- url     : https://prove2.me/submissions/4abec2f0-476e-44b3-b3b6-1190a04bf79d

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_a0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vz
import Theorems.hex_c4.hex_a5.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vzb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Mx2
theorem _root_.solution (m : Fin r) : CF ((coord (vc m))⁻¹ : Fn r) := ⟨by rw [eci, if_neg (vc_vz m).symm], by rw [eci, if_neg (vc_vzb m).symm]⟩
end Formalism.FourierDecayAlt.P.Mx2
