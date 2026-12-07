-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unif_zpow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:23.485736+00:00
-- url     : https://prove2.me/submissions/e6737b54-4039-463c-b6fc-9d8665fadafb

import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
theorem _root_.solution (n : ℤ) : (GLnLocal.uniformizer F : F) ^ n ≠ 0 := by
  rw [← Iwasawa.coe_uniformizerUnit, ← Units.val_zpow_eq_zpow_val]
  exact Units.ne_zero _
end Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
