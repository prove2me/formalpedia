-- Prove2me | solution 1 for GlobalTheory.KeyFamUnit.famUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:37.634012+00:00
-- url     : https://prove2.me/submissions/c23b322b-127f-4b91-ba5a-658a9c267d08

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsUnitThetaKeyRuleSmoothBase
import Definitions.hex_26.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsValueOfGeneric
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
import Theorems.hex_24.hex_75.Thm_GlobalTheory_KeySmoothBase_exists_unit_normal
import Theorems.hex_b2.hex_09.Thm_GlobalTheory_KeySpec_isValue_of_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
open GlobalTheory GlobalTheory.KeyFamUnit
namespace GlobalTheory.KeyFamUnit
theorem _root_.solution : ∀ κ : Rule, Funct κ → UnitSp κ → FamUnit κ := by
  intro κ hF hU S _ _ _ _ _ y
  obtain ⟨u, hu⟩ := GlobalTheory.KeySmoothBase.exists_unit_normal (κ := κ) hF hU S y
  exact ⟨u, GlobalTheory.KeySpec.isValue_of_generic κ hF hU S y u fun K _ _ f x hf hx =>
    hu K f x ((RingHom.injective_iff_ker_eq_bot f).1 hf) hx⟩
end GlobalTheory.KeyFamUnit
