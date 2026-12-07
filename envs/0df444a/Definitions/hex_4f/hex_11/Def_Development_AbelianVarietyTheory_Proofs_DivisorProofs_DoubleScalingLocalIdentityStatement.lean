-- Prove2me | Definitions.hex_4f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalIdentityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:15.198217+00:00
-- url     : https://prove2.me/theorems/4f11635b-5191-59ad-a7b5-20fb57a719ef
-- title:
--   Double Scaling Local Identity Statement
-- statement:
--   Definitions and structural lemmas for Double Scaling Local Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleScalingLocalIdentityStatement.lean

import Mathlib
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalIdentity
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


