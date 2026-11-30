-- Prove2me | solution 1 for GlobalTheory.PullLinear.prod_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:55:29.625925+00:00
-- url     : https://prove2.me/submissions/47d44d33-5b3b-445e-85bb-4f76397e4edb

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_PullLinear_im_torus
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullLinear
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.PullLinear
theorem _root_.solution {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (τ : Z ⟶ WeightPf.Te D I e)
    (χ : D.X) {U : Type} [CommGroup U] (f : (Z.left ⟶ D.P.A.left) → U) :
    ∏ k, f ((τ ≫ g.i).left ≫ D.Oφ g.pG χ k) ^ Oinvε k = 1 := by
  have e0 : ∀ k, (τ ≫ g.i).left ≫ D.Oφ g.pG χ k = D.Oφ (im g (τ ≫ g.i)) χ k := fun k =>
    WeightPf.Oφ_comp ((Over.map (thick R I e)).map (τ ≫ g.i)) g.pG χ k
  simp only [e0]
  rw [Fin.prod_univ_four, im_torus]
  change f ((1 : (Over.map (thick R I e)).obj Z ⟶ D.P.A) * cPt Z χ).left ^ (-1 : ℤ) *
    f (cPt Z χ).left ^ (1 : ℤ) * f (1 : (Over.map (thick R I e)).obj Z ⟶ D.P.A).left ^ (1 : ℤ) *
    f (1 : (Over.map (thick R I e)).obj Z ⟶ D.P.A).left ^ (-1 : ℤ) = 1
  rw [_root_.one_mul, zpow_neg_one, zpow_neg_one, zpow_one, zpow_one, inv_mul_cancel, _root_.one_mul,
    mul_inv_cancel]
end GlobalTheory.PullLinear
