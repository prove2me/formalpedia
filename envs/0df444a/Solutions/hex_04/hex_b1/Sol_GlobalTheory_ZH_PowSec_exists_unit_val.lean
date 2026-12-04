-- Prove2me | solution 1 for GlobalTheory.ZH.PowSec.exists_unit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:32.104361+00:00
-- url     : https://prove2.me/submissions/f96adfa1-398a-41a2-ba46-af68a75b7aa6

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Definitions.hex_e4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisOriginValuesRegularAndUnit
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentOnFibresOfClosedPoints
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasis
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {Q : ZHPre ρ M U₀}
variable {W : M.Z.Opens} {j : Sp Ω ⟶ W.toScheme} (hj : j ≫ W.ι = M.pt)
include hj
namespace GlobalTheory.ZH.PowSec
theorem _root_.solution (V : W.toScheme.Opens) (c : Ω)
    (h : ∀ z ∈ V, c ≠ 0 ∧ c ∈ M.O (W.ι z) ∧ c⁻¹ ∈ M.O (W.ι z)) :
    ∃ u : Γ(W.toScheme, V)ˣ, ⊤ ≤ j ⁻¹ᵁ V → valF j V u.val = c := by
  by_cases hV : ⊤ ≤ j ⁻¹ᵁ V
  swap
  · exact ⟨1, fun h => (hV h).elim⟩
  have hz : j (IsLocalRing.closedPoint Ω) ∈ V := hV trivial
  have hne : ((W.ι ''ᵁ V : M.Z.Opens) : Set M.Z).Nonempty := ⟨_, _, hz, rfl⟩
  obtain ⟨f, hf⟩ := (RatModel.mem_ringOn_iff_exists hne).1 ((RatModel.mem_ringOn (x := c)).2 (by
    rintro _ ⟨z, hz, rfl⟩; exact (h z hz).2.1))
  obtain ⟨f', hf'⟩ := (RatModel.mem_ringOn_iff_exists hne).1 ((RatModel.mem_ringOn (x := c⁻¹)).2 (by
    rintro _ ⟨z, hz, rfl⟩; exact (h z hz).2.2))
  have hu : IsUnit f := IsUnit.of_mul_eq_one f' (M.res_injective _ hne (by
    rw [map_mul, map_one, M.res_apply, M.res_apply, hf, hf', mul_inv_cancel₀ (h _ hz).1]))
  refine ⟨(hu.map (W.ι.appLE _ V (W.ι.preimage_image_eq V).ge).hom).unit, fun _ => ?_⟩
  refine (valR_appLE j W.ι _ hV f).trans ?_
  rw [hj]
  exact hf
end GlobalTheory.ZH.PowSec
