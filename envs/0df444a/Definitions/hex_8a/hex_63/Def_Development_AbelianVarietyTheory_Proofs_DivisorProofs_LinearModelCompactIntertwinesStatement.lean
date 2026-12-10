-- Prove2me | Definitions.hex_8a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactIntertwinesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactIntertwinesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:07:26.682773+00:00
-- url     : https://prove2.me/theorems/8a631775-614a-5afa-a9a4-d4de0a7504d3
-- title:
--   Linear Model Compact Intertwines Statement
-- statement:
--   Definitions and structural lemmas for Linear Model Compact Intertwines Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearModelCompactIntertwinesStatement.lean

import Mathlib
import Definitions.hex_b0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactIntertwines
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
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


