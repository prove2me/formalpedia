-- Prove2me | solution 1 for GlobalTheory.RosatiElementary.prod_ros_elementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:44:51.324153+00:00
-- url     : https://prove2.me/submissions/3b39e8f3-6ebf-44c5-bf8c-03047fbbf804

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSecPowExt
import Definitions.hex_f5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RosatiAdjPow
import Definitions.hex_e0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointOfBoxProjections
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RosatiElementary
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A A' : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] {j : ℕ}
namespace GlobalTheory.RosatiElementary
theorem _root_.solution (p : IsPowGrp A' A j) {f g : A ⟶ A} {f' g' : A' ⟶ A'} {i l : Fin j}
    (hf : ∀ s, f' ≫ p.pr s = if s = i then p.pr l ≫ f else 1)
    (hg : ∀ s, g' ≫ p.pr s = if s = l then p.pr i ≫ g else 1) {T : Over S} (x z : T ⟶ A')
    {U : Type} [CommGroup U] (h : (T.left ⟶ A.left) → U) :
    ∏ q : Fin 6 × Fin j, h (((lift x z).left ≫ rosatiφ A' f' g' q.1) ≫ (p.pr q.2).left) ^ rosatiε q.1 =
      ∏ a, h ((lift (x ≫ p.pr l) (z ≫ p.pr i)).left ≫ rosatiφ A f g a) ^ rosatiε a := by
  rw [Fintype.prod_prod_type_right, prod_ros]
  have key : ∀ s, ∏ a, h (((lift x z).left ≫ rosatiφ A' f' g' a) ≫ (p.pr s).left) ^ rosatiε a =
      (if s = i then h (((x ≫ p.pr l) ≫ f) * (z ≫ p.pr i)).left * (h ((x ≫ p.pr l) ≫ f).left)⁻¹ *
        (h (z ≫ p.pr i).left)⁻¹ * h (1 : T ⟶ A).left else 1) *
      (if s = l then (h ((x ≫ p.pr l) * ((z ≫ p.pr i) ≫ g)).left)⁻¹ * h (x ≫ p.pr l).left *
        h ((z ≫ p.pr i) ≫ g).left * (h (1 : T ⟶ A).left)⁻¹ else 1) := by
    intro s
    have := p.hom s
    refine (prod_ros f' g' x z (fun q => h (q ≫ (p.pr s).left))).trans ?_
    simp only [← Over.comp_left, MonObj.mul_comp, Category.assoc, hf, hg]
    split_ifs with h₁ h₂ h₂ <;> subst_vars <;>
      (try simp only [MonObj.comp_one, _root_.mul_one, _root_.one_mul]) <;>
      (apply Additive.ofMul.injective
       simp only [ofMul_mul, ofMul_inv, ofMul_one]
       abel)
  rw [Finset.prod_congr rfl fun s _ => key s, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.RosatiElementary
