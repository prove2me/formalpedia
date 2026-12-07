-- Prove2me | Definitions.hex_a4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:58.816126+00:00
-- url     : https://prove2.me/theorems/a4b18bc6-4e97-531e-a190-a6e8e14f4e95
-- title:
--   Ideles Abs Norm Product Statement
-- statement:
--   Definitions and structural lemmas for Ideles Abs Norm Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAbsNormProductStatement.lean

import Mathlib
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct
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


