-- Prove2me | Definitions.hex_67.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceSplittingConstantHalfRealPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceSplittingConstantHalfRealPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:35.35984+00:00
-- url     : https://prove2.me/theorems/67f9da39-2213-5af0-8469-f3da3a4265cc
-- title:
--   Doubled Space Splitting Constant Half Real Places
-- statement:
--   Definitions and structural lemmas for Doubled Space Splitting Constant Half Real Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceSplittingConstantHalfRealPlaces.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_6c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlaceStatement
import Definitions.hex_64.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExtensionAdelesEqOneOfMulConjEqOneStatement
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2DiagonalOne
import Definitions.hex_e5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponent
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
namespace GlobalTheory.RealLift.DConst
end GlobalTheory.RealLift.DConst


