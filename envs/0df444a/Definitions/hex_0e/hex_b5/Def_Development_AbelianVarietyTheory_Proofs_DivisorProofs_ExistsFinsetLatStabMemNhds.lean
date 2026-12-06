-- Prove2me | Definitions.hex_0e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetLatStabMemNhds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetLatStabMemNhds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:49.721509+00:00
-- url     : https://prove2.me/theorems/0eb57a4f-1be9-5bba-8931-fec2117bd07a
-- title:
--   Exists Finset Lat Stab Mem Nhds
-- statement:
--   Definitions and structural lemmas for Exists Finset Lat Stab Mem Nhds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetLatStabMemNhds.lean

import Mathlib
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicUnitaryProdLocalPointsMulLatticeStab
import Definitions.hex_63.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegralAdeleMulVecMemLatticeClosure
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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
namespace GlobalTheory.LatStabNbhd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LatStabNbhd


