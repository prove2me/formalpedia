-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.singular_of_dvd_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:36:32.124643+00:00
-- url     : https://prove2.me/submissions/a250b561-1129-4d00-8d5c-1763203d664d

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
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
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) {x y : 𝒪} (hx : π ∣ x)
    (hy : π ∣ y) : ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  rw [dvd_iff_residue_eq_zero hπ] at h3 h4 hx hy
  rintro ⟨-, hn⟩
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, hx, hy, h3, h4] at hn
  simp at hn
end GroundTheory.Arith.Abelian
