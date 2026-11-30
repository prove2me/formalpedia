-- Prove2me | Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:48:18.361904+00:00
-- url     : https://prove2.me/theorems/8802c3bf-17dc-544c-ac33-9c9f0484285b
-- title:
--   Period Class Injective Of Rich Charts
-- statement:
--   Definitions and structural lemmas for Period Class Injective Of Rich Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodClassInjectiveOfRichCharts.lean

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_47.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicParamOfDegZeroCompatibleStatement
import Definitions.hex_98.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
namespace GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
end GlobalTheory.AnPer.Charts


