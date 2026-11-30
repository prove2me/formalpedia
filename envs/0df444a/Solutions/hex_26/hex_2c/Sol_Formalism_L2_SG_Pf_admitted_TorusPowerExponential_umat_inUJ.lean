-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.umat_inUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:02.983807+00:00
-- url     : https://prove2.me/submissions/1ad5882d-c16b-4d5b-8fe4-5cc5ebc459ac

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution {ε : Fin n → Bool} (g : UJ ε) : (umat g)ᴴ * Jm ε * umat g = Jm ε := g.2
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
