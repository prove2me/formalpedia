-- Prove2me | solution 1 for GlobalTheory.T.ampleArithHilbertSamuel_of_principalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T18:58:56.090122+00:00
-- url     : https://prove2.me/submissions/ce7eebba-3d70-4dcc-ae4c-372ff1492061

import Mathlib
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleArithHilbertSamuelOfPrincipalisation
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_de.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleArithHilbertSamuelOfPrincipalisationStatement
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_HSNef_ampleHS_of_principalisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.Principalisation → GlobalTheory.HSNef.AmpleHS := by
  first | exact @GlobalTheory.HSNef.ampleHS_of_principalisation | exact GlobalTheory.HSNef.ampleHS_of_principalisation | (intros; apply GlobalTheory.HSNef.ampleHS_of_principalisation <;> assumption)
end _root_.GlobalTheory.T
