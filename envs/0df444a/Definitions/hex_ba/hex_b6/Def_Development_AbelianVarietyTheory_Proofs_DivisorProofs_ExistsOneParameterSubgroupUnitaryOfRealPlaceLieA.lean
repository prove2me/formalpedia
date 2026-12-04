-- Prove2me | Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneParameterSubgroupUnitaryOfRealPlaceLieA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneParameterSubgroupUnitaryOfRealPlaceLieA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:46:05.104071+00:00
-- url     : https://prove2.me/theorems/bab6f42e-3cde-592a-b7cb-271f694e150e
-- title:
--   Exists One Parameter Subgroup Unitary Of Real Place Lie A
-- statement:
--   Definitions and structural lemmas for Exists One Parameter Subgroup Unitary Of Real Place Lie A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneParameterSubgroupUnitaryOfRealPlaceLieA.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
namespace GlobalTheory.HoweD
open GlobalTheory.RealLift.OneParam
end GlobalTheory.HoweD


