-- Prove2me | Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleWithGivenOrders
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleWithGivenOrders
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:15:38.640676+00:00
-- url     : https://prove2.me/theorems/49b5d677-c5d9-553e-b3f3-d5dec55bc3fb
-- title:
--   Idele With Given Orders
-- statement:
--   Definitions and structural lemmas for Idele With Given Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleWithGivenOrders.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
namespace GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.TateUnr


