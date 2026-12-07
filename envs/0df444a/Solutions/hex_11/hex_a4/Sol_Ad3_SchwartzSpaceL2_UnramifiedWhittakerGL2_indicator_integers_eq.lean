-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.indicator_integers_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:09.576796+00:00
-- url     : https://prove2.me/submissions/10388fd8-dd09-4bf9-9e42-e5bbbb1c87ac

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
theorem _root_.solution {y : F} (hy : y ≠ 0) :
    (𝒪[F] : Set F).indicator (1 : F → ℂ) y = if 0 ≤ ord y then 1 else 0 := by
  have : y ∈ (𝒪[F] : Set F) ↔ 0 ≤ ord y := by
    rw [SetLike.mem_coe, ← mem_valBall_zero_iff, mem_valBall_iff_le_ord hy]
  by_cases h : 0 ≤ ord y
  · rw [Set.indicator_of_mem (this.2 h), if_pos h]; rfl
  · rw [Set.indicator_of_notMem (fun h' => h (this.1 h')), if_neg h]
end Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
