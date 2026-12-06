-- Prove2me | Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:27.955921+00:00
-- url     : https://prove2.me/theorems/d18a70f4-af71-5ee3-ac3a-6f860d3e7cdc
-- title:
--   Exists Levi Element Skew Good
-- statement:
--   Definitions and structural lemmas for Exists Levi Element Skew Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementSkewGood.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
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
namespace GlobalTheory.ThK
end GlobalTheory.ThK
end


