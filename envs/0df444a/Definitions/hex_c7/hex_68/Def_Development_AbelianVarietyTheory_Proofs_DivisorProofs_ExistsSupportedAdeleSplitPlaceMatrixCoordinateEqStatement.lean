-- Prove2me | Definitions.hex_c7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEqStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:04:42.290345+00:00
-- url     : https://prove2.me/theorems/c7689012-ddc2-5fd5-af4b-c440abe66e7d
-- title:
--   Exists Supported Adele Split Place Matrix Coordinate Eq Statement
-- statement:
--   Definitions and structural lemmas for Exists Supported Adele Split Place Matrix Coordinate Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedAdeleSplitPlaceMatrixCoordinateEqStatement.lean

import Mathlib
import Definitions.hex_74.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEq
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


