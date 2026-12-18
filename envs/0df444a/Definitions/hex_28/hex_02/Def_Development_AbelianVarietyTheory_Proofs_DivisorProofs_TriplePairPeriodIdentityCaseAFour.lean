-- Prove2me | Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseAFour
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseAFour
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:59:02.995061+00:00
-- url     : https://prove2.me/theorems/2802ba71-1165-5668-97da-5361797d639c
-- title:
--   Triple Pair Period Identity Case AFour
-- statement:
--   Definitions and structural lemmas for Triple Pair Period Identity Case AFour, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseAFour.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_41.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizerStatement
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleSecondStatement
import Definitions.hex_4f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleThirdStatement
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerEigenIdeleStatement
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
namespace GlobalTheory.ConeLaw
end GlobalTheory.ConeLaw


