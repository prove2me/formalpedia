-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.ratio_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:13:24.830918+00:00
-- url     : https://prove2.me/submissions/42061cfe-6e44-4df7-b5d4-2d020e3d4581

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_78.hex_6e.Thm_GlobalTheory_TorusInvariance_pullTop_eq_one
import Theorems.hex_b3.hex_ee.Thm_GlobalTheory_TorusInvariance_prod_psum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorusInvariance
theorem _root_.solution {S : Scheme.{0}} {X : Type} [AddCommGroup X] {H : Over S} [ConnectedSpace S]
    [ConnectedSpace H.left] [Module.Free ℤ X] [GrpObj H] [IsCommMonObj H]
    (i : splitTorus S X ⟶ H) [IsMonHom i] (ρ : Γ((splitTorus S X ⊗ H).left, ⊤)ˣ)
    (h : ∀ (Z : Over S) (z : Z.left), ∃ a : (Z.left ⟶ H.left) → (Z.left.presheaf.stalk z)ˣ,
      (∀ (t : Z ⟶ splitTorus S X) (y : Z ⟶ H),
        a ((t ≫ i) * y).left = gm (𝟙 Z.left) z ⊤ (pullTop (lift t y) ρ) * a y.left) ∧
      (∀ (t t' : Z ⟶ splitTorus S X) (y : Z ⟶ H),
        ∏ k : thK.{0}, a (psum H ![t ≫ i, t' ≫ i, y] k.down).left ^ thε k =
          ∏ k : thK.{0}, a (psum H ![1, 1, y] k.down).left ^ thε k) ∧
      ∀ t : Z ⟶ splitTorus S X, a ((t ≫ i).left ≫ (ι[H]).left) * a (1 : Z ⟶ H).left =
        a (t ≫ i).left * a ((1 : Z ⟶ H).left ≫ (ι[H]).left))
    (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ H) : pullTop (lift t y) ρ = 1 := by
  choose a k c s using h
  have o : ∀ (Z : Over S) (z : Z.left) (t : Z ⟶ splitTorus S X), a Z z (t ≫ i).left =
      gm (𝟙 Z.left) z ⊤ (pullTop (lift t 1) ρ) * a Z z (1 : Z ⟶ H).left := fun Z z t => by
    have := k Z z t 1
    rwa [_root_.mul_one] at this
  refine pullTop_eq_one i ρ (fun Z t t' => unit_ext fun z _ => ?_) (fun Z t t' y => unit_ext fun z _ => ?_)
    (fun Z t => unit_ext fun z _ => ?_) Z t y
  · have e := o Z z (t * t')
    rw [MonObj.mul_comp, k, o, ← _root_.mul_assoc] at e
    rw [map_mul]
    exact (mul_right_cancel e).symm
  · have e := c Z z t t' y
    rw [prod_psum, prod_psum, ← MonObj.mul_comp t t', _root_.one_mul, _root_.one_mul, k, k, k, o, o, o] at e
    have d := congrArg Additive.ofMul e
    apply Additive.ofMul.injective
    simp only [map_mul, ofMul_mul, ofMul_inv] at d ⊢
    linear_combination (norm := abel) d
  · have e := s Z z t
    have i₁ : (t ≫ i) ≫ ι[H] = t⁻¹ ≫ i := by rw [GrpObj.inv_comp, Hom.inv_def]
    have i₂ : (1 : Z ⟶ H) ≫ ι[H] = 1 := by rw [← Hom.inv_def, inv_one]
    rw [← Over.comp_left, ← Over.comp_left, i₁, i₂, o, o] at e
    exact mul_right_cancel (mul_right_cancel e)
end GlobalTheory.TorusInvariance
