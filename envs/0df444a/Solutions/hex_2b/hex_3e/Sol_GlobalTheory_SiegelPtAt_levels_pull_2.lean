-- Prove2me | solution 2 for GlobalTheory.SiegelPtAt.levels_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:42.611216+00:00
-- url     : https://prove2.me/submissions/0ab37cbf-7350-4c69-b947-120742f1f99c

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ae.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSquareRootWeilPairingStandardStatement
import Definitions.hex_93.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUnimodularRiemannFormStatement
import Definitions.hex_5f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeLiftOfLevelSectionStatement
import Definitions.hex_45.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBasisCongrLevelModStatement
import Definitions.hex_a1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelPeriodOfSymplecticBasisStatement
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolUnifCompLinearEquivExistsStatement
import Definitions.hex_16.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodTorusComplexPointSiegelFamily
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_18.hex_8a.Thm_GlobalTheory_SiegelNearby_exists_section_pull
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_SiegelNearby_toUnit_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM GlobalTheory.KeyFam
open GlobalTheory GlobalTheory.SiegelPtAt
namespace GlobalTheory.SiegelPtAt
theorem _root_.solution {h k : ℕ} {o : Type} [CommRing o] {ζ : o} {S : Scheme.{0}} {s : S ⟶ Sp o}
    (c : SiegPre h k ζ s) (p : Sp ℂ ⟶ S) (P : Out.PolAV (Sp ℂ)) (φ : P.A.left ⟶ c.A.left) (hsq : SqOf P c p φ) :
    ∃ lev : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ P.A),
      (∀ a, (lev a).left ≫ φ = p ≫ (c.lev a).left) ∧ (∀ a b, lev (a + b) = lev a * lev b) ∧
        ∀ a, lev a ^ k = 1 := by
  choose l hl hl' using fun a => GlobalTheory.SiegelNearby.exists_section_pull hsq.1 (c.lev a) k (c.lev_tors a)
  refine ⟨l, hl', fun a b => ?_, hl⟩
  have key := hsq.1.2 (𝟙_ (Over (Sp ℂ))) (l a) (l b) (toUnit _ ≫ c.lev a) (toUnit _ ≫ c.lev b)
    (by rw [Over.comp_left, GlobalTheory.SiegelNearby.toUnit_left, hl']; exact congrArg (· ≫ _) (Category.id_comp p))
    (by rw [Over.comp_left, GlobalTheory.SiegelNearby.toUnit_left, hl']; exact congrArg (· ≫ _) (Category.id_comp p))
  rw [← MonObj.comp_mul, ← c.lev_add, Over.comp_left, GlobalTheory.SiegelNearby.toUnit_left] at key
  apply Over.OverMorphism.ext
  apply hsq.1.1.hom_ext
  · rw [hl', ← key]; exact (Category.id_comp _).symm
  · rw [Over.w, Over.w]
end GlobalTheory.SiegelPtAt
