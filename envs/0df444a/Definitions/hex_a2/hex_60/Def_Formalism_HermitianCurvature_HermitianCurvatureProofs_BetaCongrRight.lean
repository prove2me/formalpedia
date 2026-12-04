-- Prove2me | Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:02:24.176368+00:00
-- url     : https://prove2.me/theorems/a260932f-98b8-5daa-9c80-91f8694f11da
-- title:
--   Beta Congr Right
-- statement:
--   Definitions and structural lemmas for Beta Congr Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaCongrRight.lean

import Definitions.hex_82.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormModel
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section comp
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
end comp
section beta
open Formalism.FourierDecayAlt.P.JCx2 Filter
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end beta
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2
end Formalism.FourierDecayAlt.P


