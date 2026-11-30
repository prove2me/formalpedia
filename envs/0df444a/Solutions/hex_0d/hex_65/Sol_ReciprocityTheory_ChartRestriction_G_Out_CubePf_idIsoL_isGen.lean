-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.CubePf.idIsoL_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:20:13.391596+00:00
-- url     : https://prove2.me/submissions/181c09ff-6294-4274-ab71-00c5233cc941

import Definitions.hex_ab.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_Transfer
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_e5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_SubAddEqZeroOfEqAdd
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_19.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_cocycle
import Theorems.hex_a6.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_div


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi
open ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison (gU unit_ext gU_res)
variable {X : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Out.CubePf
theorem _root_.solution {L : LB X} (hL : L.IsLB) : (idIsoL L).IsGen := by
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  apply unit_ext
  intro x hx
  have h11 : x ∈ L.U p₁ := hx.1.1
  have h12 : x ∈ L.U p₂ := hx.1.2
  have h21 : x ∈ L.U q₁ := hx.2.1
  have h22 : x ∈ L.U q₂ := hx.2.2
  rw [map_mul, gU_res, gU_res]
  erw [Transport.gU_div L L (p₁, p₂) (q₁, q₂) x hx.1 hx.2]
  have c1 := Transport.gU_cocycle hL x h11 h21 h22
  have c2 := Transport.gU_cocycle hL x h11 h12 h22
  show gU x (⟨h11, h12⟩ : x ∈ L.U p₁ ⊓ L.U p₂) (L.g p₁ p₂) =
    gU x (⟨h11, h21⟩ : x ∈ L.U p₁ ⊓ L.U q₁) (L.g p₁ q₁) *
      (gU x (⟨h12, h22⟩ : x ∈ L.U p₂ ⊓ L.U q₂) (L.g p₂ q₂))⁻¹ *
      gU x (⟨h21, h22⟩ : x ∈ L.U q₁ ⊓ L.U q₂) (L.g q₁ q₂)
  rw [eq_mul_inv_of_mul_eq c2, ← c1, mul_right_comm]
end ReciprocityTheory.ChartRestriction.G.Out.CubePf
