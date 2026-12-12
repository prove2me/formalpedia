-- Prove2me | Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedSpanTranslateGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedSpanTranslateGenerators
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:08:47.056705+00:00
-- url     : https://prove2.me/theorems/2d68a262-40dc-56d4-9781-8dbb28316371
-- title:
--   Augmented Span Translate Generators
-- statement:
--   Definitions and structural lemmas for Augmented Span Translate Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AugmentedSpanTranslateGenerators.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarGlHaarIntegralStatement
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarSpanGlIntegralStatement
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
open scoped Classical
namespace GlobalTheory.CoinvFullRank
end GlobalTheory.CoinvFullRank


