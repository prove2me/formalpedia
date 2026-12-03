-- Prove2me | Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:27:42.002396+00:00
-- url     : https://prove2.me/theorems/c8b4c557-f7e7-53e7-b5da-06fdba45e180
-- title:
--   Adelic Theta Distribution Sum Product Function
-- statement:
--   Definitions and structural lemmas for Adelic Theta Distribution Sum Product Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaDistributionSumProductFunction.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
namespace GlobalTheory.ThetaBox
end GlobalTheory.ThetaBox


