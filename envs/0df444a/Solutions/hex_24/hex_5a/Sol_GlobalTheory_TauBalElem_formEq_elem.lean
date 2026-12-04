-- Prove2me | solution 1 for GlobalTheory.TauBalElem.formEq_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:15.959628+00:00
-- url     : https://prove2.me/submissions/287d0e1b-f7f6-4e96-ad9f-ca7a4c8f1010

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
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBalPow
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointBalancedPowerLift
import Theorems.hex_55.hex_fe.Thm_GlobalTheory_TauBalElem_prod_two_single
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TauBalElem
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.TauBalBox
namespace GlobalTheory.TauBalElem
theorem _root_.solution {S : Scheme.{0}} {A A' : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A']
    {j : ℕ} (p : IsPowGrp A' A j) (f g : A ⟶ A) (f' g' : A' ⟶ A') (i l : Fin j)
    (hf : ∀ s, f' ≫ p.pr s = if s = i then p.pr l ≫ f else 1)
    (hg : ∀ s, g' ≫ p.pr s = if s = l then p.pr i ≫ g else 1) :
    FormEq (fun k => (lift (fst A' A' ≫ p.pr l) (snd A' A' ≫ p.pr i)).left ≫ rosatiφ A f g k) rosatiε
      (fun q : Fin 6 × Fin j => rosatiφ A' f' g' q.1 ≫ (p.pr q.2).left) (fun q => rosatiε q.1) := by
  intro U _ h
  let H : (A' ⊗ A' ⟶ A) → U := fun q => h q.left
  let P : Fin j → U := fun s => H ((fst A' A' ≫ f' ≫ p.pr s) * (snd A' A' ≫ p.pr s)) *
    (H (fst A' A' ≫ f' ≫ p.pr s))⁻¹ * (H (snd A' A' ≫ p.pr s))⁻¹
  let Q : Fin j → U := fun s => (H ((fst A' A' ≫ p.pr s) * (snd A' A' ≫ g' ≫ p.pr s)))⁻¹ *
    H (fst A' A' ≫ p.pr s) * H (snd A' A' ≫ g' ≫ p.pr s)
  have e : ∀ s, ∏ a, h (rosatiφ A' f' g' a ≫ (p.pr s).left) ^ rosatiε a = P s * Q s := fun s => by
    haveI := p.hom s
    have := prod_ros f' g' (fst A' A') (snd A' A') (fun q => h (q ≫ (p.pr s).left))
    rw [lift_fst_snd] at this
    simp only [Over.id_left, Category.id_comp, ← Over.comp_left, MonObj.mul_comp, Category.assoc] at this
    refine this.trans ?_
    simp only [P, Q, H, _root_.mul_assoc]
  rw [Fintype.prod_prod_type_right, Finset.prod_congr rfl fun s _ => e s,
    prod_two_single P Q i l (H 1) (fun s hs => by
      simp only [P, hf s, if_neg hs, MonObj.comp_one, _root_.one_mul]
      rw [mul_right_comm, mul_inv_cancel, _root_.one_mul]) (fun s hs => by
      simp only [Q, hg s, if_neg hs, MonObj.comp_one, _root_.mul_one]
      rw [inv_mul_cancel, _root_.one_mul])]
  refine (prod_ros f g _ _ h).trans ?_
  simp only [P, Q, H, hf i, hg l, if_true, Category.assoc, _root_.mul_assoc]
end GlobalTheory.TauBalElem
