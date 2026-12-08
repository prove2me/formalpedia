-- Prove2me | Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralEqual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralEqual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T01:10:50.890707+00:00
-- url     : https://prove2.me/theorems/b4af2559-82bf-53b9-8786-ecb35693cd3d
-- title:
--   Config ATheta Integral Equal
-- statement:
--   Definitions and structural lemmas for Config ATheta Integral Equal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaIntegralEqual.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_64.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExistsStatement
import Definitions.hex_ec.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwineStatement
import Definitions.hex_f7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleFourthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
namespace GlobalTheory.BumpMult
end GlobalTheory.BumpMult


