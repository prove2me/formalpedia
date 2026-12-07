-- Prove2me | Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixMapInjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixMapInjectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:51.92651+00:00
-- url     : https://prove2.me/theorems/fcea621f-8037-5be0-a8f7-27d191fb067d
-- title:
--   Local Matrix Map Injective Statement
-- statement:
--   Definitions and structural lemmas for Local Matrix Map Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixMapInjectiveStatement.lean

import Mathlib
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixMapInjective
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_a3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksSubOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.KSplit
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.DblScal
open scoped Matrix


