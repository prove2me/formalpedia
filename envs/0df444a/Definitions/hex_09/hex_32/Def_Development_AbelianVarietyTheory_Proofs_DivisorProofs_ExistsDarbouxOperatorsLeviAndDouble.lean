-- Prove2me | Definitions.hex_09.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDarbouxOperatorsLeviAndDouble
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDarbouxOperatorsLeviAndDouble
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:47:29.052152+00:00
-- url     : https://prove2.me/theorems/09323cc4-79eb-554d-bce1-8468d112de23
-- title:
--   Exists Darboux Operators Levi And Double
-- statement:
--   Definitions and structural lemmas for Exists Darboux Operators Levi And Double, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDarbouxOperatorsLeviAndDouble.lean

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GlobalTheory.AdelicSvN GlobalTheory.AdelicSvNLevi
namespace GlobalTheory.TowU.LeviModel
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.TowU.LeviModel
end


