-- Prove2me | Definitions.hex_91.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSmoothParabolic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSmoothParabolic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:20.997484+00:00
-- url     : https://prove2.me/theorems/9117751e-1e52-59ee-9074-92d870b1f99f
-- title:
--   Constant Term Smooth Parabolic
-- statement:
--   Definitions and structural lemmas for Constant Term Smooth Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSmoothParabolic.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealOneParamProductChartAdelicUnitaryStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivRealOneParamProductLevelStatement
import Definitions.hex_89.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFamiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ConstTermSmooth
end GlobalTheory.ConstTermSmooth
end


