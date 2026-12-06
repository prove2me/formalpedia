-- Prove2me | Definitions.hex_6d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousHomUnitaryRealPlacesOrthonormalJ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousHomUnitaryRealPlacesOrthonormalJ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:07:48.375872+00:00
-- url     : https://prove2.me/theorems/6d9ec4d4-3e9c-57d7-827d-d9d5e39ec6f4
-- title:
--   Exists Continuous Hom Unitary Real Places Orthonormal J
-- statement:
--   Definitions and structural lemmas for Exists Continuous Hom Unitary Real Places Orthonormal J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousHomUnitaryRealPlacesOrthonormalJ.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_38.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix RealInnerProductSpace
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open scoped Classical
noncomputable section
namespace GlobalTheory.RealLiftComp
open Matrix GlobalTheory.RealLiftGen
end GlobalTheory.RealLiftComp


