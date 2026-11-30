-- Prove2me | Definitions.hex_95.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphism
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:23:34.281132+00:00
-- url     : https://prove2.me/theorems/9559567f-ae41-512e-827d-d0e30ceabf56
-- title:
--   Cochain Eq Of Same Degree Chart Morphism
-- statement:
--   Definitions and structural lemmas for Cochain Eq Of Same Degree Chart Morphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CochainEqOfSameDegreeChartMorphism.lean

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_8e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZero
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


