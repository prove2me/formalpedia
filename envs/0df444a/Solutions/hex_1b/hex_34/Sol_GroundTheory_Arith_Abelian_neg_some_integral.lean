-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.neg_some_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:45.087171+00:00
-- url     : https://prove2.me/submissions/f12b1c6f-4d84-4395-b271-7e78fdb99477

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
omit [IsFractionRing 𝒪 K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [DecidableEq K] {x y : 𝒪} (h : (curveK K W).Nonsingular (ι x) (ι y)) :
    ∃ h', -(Point.some _ _ h : (curveK K W).Point) =
      Point.some (ι x) (ι (-y - W.a₁ * x - W.a₃)) h' := by
  have e : (curveK K W).negY (ι x) (ι y) = ι (-y - W.a₁ * x - W.a₃) := by
    simp [negY]
  refine ⟨e ▸ (nonsingular_neg _ _).2 h, ?_⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, e⟩
end GroundTheory.Arith.Abelian
