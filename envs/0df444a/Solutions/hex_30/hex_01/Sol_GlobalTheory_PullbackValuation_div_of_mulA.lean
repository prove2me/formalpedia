-- Prove2me | solution 1 for GlobalTheory.PullbackValuation.div_of_mulA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:32:21.768552+00:00
-- url     : https://prove2.me/submissions/c2501e45-5b76-4a06-854b-a3259c8b1a62

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div_sec
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.PullbackValuation
theorem _root_.solution (hL : Laws) (D : DegPre V) {ϖ : V} (hϖ : ϖ ≠ 0) (N : ℕ) (hN : 1 ≤ N) {k : ℕ} {χ : D.X}
    (σ : D.SecB k χ) (h : ∀ (x : D.P.A.left) J, Good D.P.L x J →
      cst D.P.A.hom x ϖ ∣ sval σ (mulA D.P.A N).left x J) :
    ∃ σ' : D.SecB k χ, ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) J, Good D.P.L z J →
      sval σ r z J = cst (r ≫ D.P.A.hom) z ϖ * sval σ' r z J := by
  have := D.P.isAb.smooth
  obtain ⟨-, hflat, hsurj, -⟩ := hL.mulN _ D.P N hN
  obtain ⟨σ', hσ'⟩ := exists_div_sec D.P.A.hom hϖ σ fun j y hy => by
    obtain ⟨x, rfl⟩ := (mulA D.P.A N).left.surjective y
    apply dvd_descend (mulA D.P.A N).left x
    choose J hJ using fun ψ : D.P.A.left ⟶ D.P.A.left => exists_chart D.P.isLB (ψ x)
    rw [H1.cst_stalkMap, Over.w]
    exact (congrArg (cst D.P.A.hom x ϖ ∣ ·) ((gs_stalkMap _ x _ hy _).symm.trans
      (sec_trans σ (mulA D.P.A N).left x hy (Good.mem hJ _ _)))).mpr ((h x J hJ).mul_left _)
  refine ⟨σ', fun Z r z J hJ => ?_⟩
  have hm := hJ.mem (D.famφB χ) r
  exact (congrArg (gs r z _) (hσ' _)).trans ((gs_mul r z _ hm _ _).trans
    (congrArg₂ (· * ·) (gs_constFn D.P.A.hom _ r z hm ϖ) rfl))
end GlobalTheory.PullbackValuation
