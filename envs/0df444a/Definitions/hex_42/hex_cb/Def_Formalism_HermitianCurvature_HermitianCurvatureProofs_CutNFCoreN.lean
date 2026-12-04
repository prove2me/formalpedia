-- Prove2me | Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:32.053345+00:00
-- url     : https://prove2.me/theorems/42cba014-312d-5179-a239-a482149e72f7
-- title:
--   Cut NFCore N
-- statement:
--   Definitions and structural lemmas for Cut NFCore N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreN.lean

import Definitions.hex_7e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNExt
import Definitions.hex_a0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFBddPtw
import Definitions.hex_62.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTrNormKB
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Definitions.hex_59.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtwAsm
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
section aux
variable {P : M.Par}
end aux
end
end Formalism.FourierDecayAlt.P.CutBP


