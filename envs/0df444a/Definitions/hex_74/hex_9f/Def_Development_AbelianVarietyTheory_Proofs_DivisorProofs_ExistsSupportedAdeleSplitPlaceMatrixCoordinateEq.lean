-- Prove2me | Definitions.hex_74.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAdeleSplitPlaceMatrixCoordinateEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:12.760103+00:00
-- url     : https://prove2.me/theorems/749f622d-6d98-598e-a224-80ff13ce5499
-- title:
--   Exists Supported Adele Split Place Matrix Coordinate Eq
-- statement:
--   Definitions and structural lemmas for Exists Supported Adele Split Place Matrix Coordinate Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedAdeleSplitPlaceMatrixCoordinateEq.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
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
namespace GlobalTheory.VacLift
end GlobalTheory.VacLift


