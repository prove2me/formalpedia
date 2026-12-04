-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.sites_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:50:34.417234+00:00
-- url     : https://prove2.me/submissions/a2c3d7e8-3f99-4228-8e80-1d89d315a785

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_00.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_sites_eq
import Theorems.hex_f4.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_sitesOKM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.SitesOKD := by
  intro P D hD l
  have : Fact (D.Laws P.TT) := ⟨hD⟩
  rw [sites_eq]
  exact sitesOKM P D l
end Formalism.FourierDecayAlt.P
