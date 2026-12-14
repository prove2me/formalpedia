-- Prove2me | Definitions.hex_98.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTwelfth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTwelfth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:12.618944+00:00
-- url     : https://prove2.me/theorems/98d95e2d-0ce1-5eae-8f2c-418868cd240e
-- title:
--   Seesaw Pair Plane Descent Twelfth
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Plane Descent Twelfth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentTwelfth.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaLiftStatement
import Definitions.hex_49.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneFourierStatement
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
namespace GlobalTheory.KernelBoundOnK
open scoped Classical
end GlobalTheory.KernelBoundOnK
namespace GlobalTheory.KernelBoundOnK
end GlobalTheory.KernelBoundOnK


