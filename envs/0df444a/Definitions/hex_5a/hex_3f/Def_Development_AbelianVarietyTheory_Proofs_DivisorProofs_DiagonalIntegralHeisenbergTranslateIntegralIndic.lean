-- Prove2me | Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalIntegralHeisenbergTranslateIntegralIndic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalIntegralHeisenbergTranslateIntegralIndic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:19:54.58824+00:00
-- url     : https://prove2.me/theorems/5a3f01ab-e268-4187-9cfc-253ebded7836
-- title:
--   Diagonal Integral Heisenberg Translate Integral Indic
-- statement:
--   Definitions and structural lemmas for Diagonal Integral Heisenberg Translate Integral Indic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalIntegralHeisenbergTranslateIntegralIndic.lean

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertLagInd
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {κ : Type} [Fintype κ]
end GlobalTheory.InertLagInd
namespace GlobalTheory.InertLagInd
end GlobalTheory.InertLagInd
end


