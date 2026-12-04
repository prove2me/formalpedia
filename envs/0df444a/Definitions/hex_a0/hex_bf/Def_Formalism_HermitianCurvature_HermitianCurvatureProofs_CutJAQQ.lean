-- Prove2me | Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:55.783537+00:00
-- url     : https://prove2.me/theorems/a0bf02be-3d8f-5684-8437-47305a3c70f0
-- title:
--   Cut JAQQ
-- statement:
--   Definitions and structural lemmas for Cut JAQQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAQQ.lean

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_59.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQ
import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
import Definitions.hex_cd.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundedOperatorsSquareIntegrable
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_32.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPhi
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
noncomputable section
def JAAssembleQQ : Prop :=
  JDHatOpQQ → JDHatBdd → JDJComm → JDCCLower → TransferSquareIntegrable → BoundedOperatorsSquareIntegrable → JABddOpQQ → JABddStar → JAIsAdj → JAPhiOp →
    JAStarOp → JAGroupAdj → JALocCC → JAFFStable → JAdjTrQQ
end
end Formalism.FourierDecayAlt.P.CutMP.JA


