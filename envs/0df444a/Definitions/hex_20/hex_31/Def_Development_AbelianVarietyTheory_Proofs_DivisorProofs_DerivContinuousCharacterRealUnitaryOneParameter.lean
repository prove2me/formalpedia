-- Prove2me | Definitions.hex_20.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivContinuousCharacterRealUnitaryOneParameter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivContinuousCharacterRealUnitaryOneParameter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:09:10.953103+00:00
-- url     : https://prove2.me/theorems/20318aa2-6a7f-565b-b4a4-1be96f7999b0
-- title:
--   Deriv Continuous Character Real Unitary One Parameter
-- statement:
--   Definitions and structural lemmas for Deriv Continuous Character Real Unitary One Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivContinuousCharacterRealUnitaryOneParameter.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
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
namespace GlobalTheory.HoweD
open scoped Matrix
open GlobalTheory.RealLift.OneParam GlobalTheory.RealLift.CharTrace
end GlobalTheory.HoweD


