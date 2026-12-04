-- Prove2me | Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:36:28.059436+00:00
-- url     : https://prove2.me/theorems/845e17ae-e769-5bc2-8f0c-56450040e765
-- title:
--   Archimedean Frame Character Factorization
-- statement:
--   Definitions and structural lemmas for Archimedean Frame Character Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanFrameCharacterFactorization.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_82.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitaryStatement
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterMaximalCompactDetPowStatement
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotationStatement
import Definitions.hex_02.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
namespace GlobalTheory.RealLift.CharTrace
open scoped Matrix
open GlobalTheory.RealLift.OneParam
variable {R S : ℕ}
end GlobalTheory.RealLift.CharTrace


