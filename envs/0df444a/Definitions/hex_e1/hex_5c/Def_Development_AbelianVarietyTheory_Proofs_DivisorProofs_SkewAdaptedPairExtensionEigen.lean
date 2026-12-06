-- Prove2me | Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairExtensionEigen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairExtensionEigen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:05.846763+00:00
-- url     : https://prove2.me/theorems/e15cef5d-5df0-5b6e-b247-fc83f39a2706
-- title:
--   Skew Adapted Pair Extension Eigen
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Extension Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairExtensionEigen.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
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
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.EvLevi
end GlobalTheory.EvLevi
end


