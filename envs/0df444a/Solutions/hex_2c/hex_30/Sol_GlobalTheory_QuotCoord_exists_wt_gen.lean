-- Prove2me | solution 1 for GlobalTheory.QuotCoord.exists_wt_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:29.415688+00:00
-- url     : https://prove2.me/submissions/cad6a23e-5e01-4efc-83f9-0a79c69b6397

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CommGroupCommonFactorQuotientCancel
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Theorems.hex_0d.hex_6e.Thm_GlobalTheory_QuotCoord_exists_flat
import Theorems.hex_f3.hex_e3.Thm_GlobalTheory_QuotCoord_comp_tact
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a1.hex_03.Thm_GlobalTheory_WtBundle_gm_of_isWt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QuotCoord
open WeightGen
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
namespace GlobalTheory.QuotCoord
theorem _root_.solution (i : splitTorus S X ⟶ G) {Y B : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K]
    {φ : K → (B ⟶ Y)} {ε : K → ℤ} (f : G.left ⟶ B)
    (hf : (tact i).left ≫ f = (snd (splitTorus S X) G).left ≫ f) (χ : X)
    (u : LB.Gen ((LB.LinComb L φ ε).pull f)) (hu : u.IsGen) (hw : ∀ j, IsWt i _ (u.s j).val χ) :
    ∃ t : LB.Gen (LB.LinComb L (fun k => f ≫ φ k) ε), t.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (splitTorus S X ⊗ G).left) (z : Z) (J), Good L z J →
        val t (r ≫ (tact i).left) z J = wt X G χ Z r z * val t (r ≫ (snd (splitTorus S X) G).left) z J := by
  obtain ⟨t, ht, hv⟩ := exists_flat f u hu
  refine ⟨t, ht, fun Z r z J hJ => ?_⟩
  have m := hJ.mem (fun k => f ≫ φ k) (r ≫ (snd (splitTorus S X) G).left)
  have m' := hJ.mem (fun k => f ≫ φ k) (r ≫ (tact i).left)
  have e : ∀ k, J ((r ≫ (tact i).left) ≫ f ≫ φ k) = J ((r ≫ (snd (splitTorus S X) G).left) ≫ f ≫ φ k) :=
    fun k => by rw [Category.assoc, Category.assoc, reassoc_of% hf]
  rw [funext e] at m'
  rw [val_of _ (r ≫ (tact i).left) z J _ e]
  obtain ⟨n, v⟩ := hv Z _ z _ m
  obtain ⟨n', v'⟩ := hv Z _ z _ m'
  refine v'.trans (Eq.trans ?_ (congrArg _ v).symm)
  let Z' : Over S := Over.mk (r ≫ (splitTorus S X ⊗ G).hom)
  let ρ : Z' ⟶ splitTorus S X ⊗ G := Over.homMk r rfl
  have k := WtBundle.gm_of_isWt (hw fun _ => fun k => J ((r ≫ (snd (splitTorus S X) G).left) ≫ f ≫ φ k))
    (ρ ≫ fst _ _) (ρ ≫ snd _ _) z (by rw [← comp_tact]; exact n') n
  rw [← comp_tact, ← gm_charUnit] at k
  exact k
end GlobalTheory.QuotCoord
