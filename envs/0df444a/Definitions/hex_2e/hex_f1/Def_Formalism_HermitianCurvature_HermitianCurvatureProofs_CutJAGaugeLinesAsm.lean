-- Prove2me | Definitions.hex_2e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesAsm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:15:35.776862+00:00
-- url     : https://prove2.me/theorems/2ef16b97-7641-5f56-aca9-9db143965c9b
-- title:
--   Cut JAGauge Lines Asm
-- statement:
--   Definitions and structural lemmas for Cut JAGauge Lines Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGaugeLinesAsm.lean

import Definitions.hex_57.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesCut
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
import Definitions.hex_7c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLIsoAlg
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
noncomputable section
namespace AsmPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end AsmPf
end
end Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL


