-- Prove2me | Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSplittingsDifferByCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSplittingsDifferByCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:54:31.388902+00:00
-- url     : https://prove2.me/theorems/4a95577f-ee1f-5801-ad22-4f04b6cda2ae
-- title:
--   Archimedean Splittings Differ By Character
-- statement:
--   Definitions and structural lemmas for Archimedean Splittings Differ By Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSplittingsDifferByCharacter.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchroedingerSchurCommutingOperatorScalarStatement
import Definitions.hex_e6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryStandardCharacter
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
open GlobalTheory.HoweD
noncomputable section
namespace GlobalTheory.HoweD.SplitScalar
open GlobalTheory.SplitScalar
end GlobalTheory.HoweD.SplitScalar


