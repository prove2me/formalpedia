-- Prove2me | solution 1 for Formalism.L2.SG.Pf.harishChandra_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:24.835463+00:00
-- url     : https://prove2.me/submissions/14dbf0d1-e7ef-438b-8c79-db90e73069c1

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_dc.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_KFinSmooth
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Theorems.hex_83.hex_56.Thm_Formalism_L2_SG_Pf_admitted_hcMultDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.MainNotions.BridgeCPX.HCMultDS := Formalism.L2.SG.Pf.admitted.hcMultDS
end Formalism.L2.SG.Pf
