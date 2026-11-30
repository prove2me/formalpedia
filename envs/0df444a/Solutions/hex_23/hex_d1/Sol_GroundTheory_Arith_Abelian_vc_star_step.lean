-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.vc_star_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:45:59.941043+00:00
-- url     : https://prove2.me/submissions/c84de905-2b6f-474b-a100-aa2db89cb6d3

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ 2 * A₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : W.a₆ = π ^ 4 * A₆) {Y₁ : 𝒪} (hQ : π ∣ Y₁ ^ 2 + A₃ * Y₁ - A₆)
    (hD : π ∣ 2 * Y₁ + A₃) :
    let W' := (⟨1, 0, 0, π ^ 2 * Y₁⟩ : VariableChange 𝒪) • W
    π ∣ W'.a₁ ∧ π ^ 2 ∣ W'.a₂ ∧ π ^ 3 ∣ W'.a₃ ∧ π ^ 3 ∣ W'.a₄ ∧ π ^ 5 ∣ W'.a₆ := by
  intro W'
  simp only [W', variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₄, hB₄⟩ := h4
  obtain ⟨Z, hZ⟩ := hD
  obtain ⟨Z', hZ'⟩ := hQ
  rw [hA₁, hB₂, h3, hB₄, h6]
  refine ⟨⟨A₁, by ring⟩, ⟨B₂, by ring⟩, ⟨Z, ?_⟩, ⟨B₄ - Y₁ * A₁, by ring⟩, ⟨-Z', ?_⟩⟩
  · linear_combination π ^ 2 * hZ
  · linear_combination (-π ^ 4) * hZ'
end GroundTheory.Arith.Abelian
