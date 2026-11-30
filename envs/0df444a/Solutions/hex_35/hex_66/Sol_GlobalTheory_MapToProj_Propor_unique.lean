-- Prove2me | solution 1 for GlobalTheory.MapToProj.Propor.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:52.386981+00:00
-- url     : https://prove2.me/submissions/b8e8f753-be74-43d3-917c-2a32953f7f65

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_MapToProj_ratio_gs
import Theorems.hex_06.hex_b9.Thm_GlobalTheory_MapToProj_gs_cst
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_c0.hex_84.Thm_GlobalTheory_SecRingIso_hom_ext_affine
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.MapToProj
open MvPolynomial TopologicalSpace SecRingIso LBGerm
variable {R : Type} [CommRing R] {X X' Y Z : Scheme.{0}} {H : LB X} {H' : LB X'} {n : ℕ}
  {s : Fin (n + 1) → H.Sec} {s' : Fin (n + 1) → H'.Sec}
namespace GlobalTheory.MapToProj
namespace Propor
theorem _root_.solution (f : X ⟶ Spec (CommRingCat.of R)) {φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'} (h₁ : Propor s s' φ₁ ψ)
    (h₂ : Propor s s' φ₂ ψ) (e : φ₁ ≫ f = φ₂ ≫ f) {i : Fin (n + 1)} (ha : IsAffineOpen (nonzeroLocus (s i)))
    {r : Fin (n + 1) → Γ(X, nonzeroLocus (s i))} (hr : IsRatioFamily s i r)
    (hs : Function.Surjective (eval₂Hom (cst f _) r)) (hψ : ∀ z, ψ z ∈ nonzeroLocus (s' i)) : φ₁ = φ₂ := by
  have m₁ := fun z => ((h₁ z).1 i).2 (hψ z)
  have m₂ := fun z => ((h₂ z).1 i).2 (hψ z)
  refine hom_ext_affine ha m₁ m₂ fun g z => ?_
  obtain ⟨p, rfl⟩ := hs g
  obtain ⟨k', hk'⟩ := exists_chart_of_mem_nonzeroLocus (hψ z)
  have key : ∀ χ : Z ⟶ X, Propor s s' χ ψ → ∀ j,
      gs χ z _ (r j) * gs ψ z _ ((s' i).f k') = gs ψ z _ ((s' j).f k') := fun χ hχ j => by
    have m := ((hχ z).1 i).2 (hψ z)
    obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus m
    refine ((mem_nonzeroLocus_iff_pull _ χ z hk).1 m).mul_left_cancel ?_
    rw [← (hχ z).2 j i k k' hk hk', ratio_gs hr χ z m hk j]
    ring
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C, gs_cst f _ z _ (m₁ z), gs_cst f _ z _ (m₂ z), e]
  | add p q hp hq => rw [map_add, gs_add _ z _ (m₁ z), gs_add _ z _ (m₂ z), hp, hq]
  | mul_X p j hp =>
    rw [map_mul, gs_mul _ z _ (m₁ z), gs_mul _ z _ (m₂ z), hp, eval₂Hom_X']
    exact congrArg _ (((mem_nonzeroLocus_iff_pull _ ψ z hk').1 (hψ z)).mul_right_cancel
      ((key _ h₁ j).trans (key _ h₂ j).symm))
end Propor
end GlobalTheory.MapToProj
