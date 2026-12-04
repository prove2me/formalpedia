-- Prove2me | solution 1 for GlobalTheory.LevelCusp.isMatch_of_isUStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:43:26.182897+00:00
-- url     : https://prove2.me/submissions/0f2a0af4-145c-4868-a60b-f35cd823fe98

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_e9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelAutomorphismPeriodFamily
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsStabiliserInvariantPullBoundedSection
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCusp
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped Matrix ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LevelCusp
theorem _root_.solution (X : Data E r) {a : GL (Fin r) E} (h : IsUStab X.Gm X.Λ a) : IsMatch X X a :=
  ⟨rfl, rfl, rfl, h.1, h.2⟩
end GlobalTheory.LevelCusp
