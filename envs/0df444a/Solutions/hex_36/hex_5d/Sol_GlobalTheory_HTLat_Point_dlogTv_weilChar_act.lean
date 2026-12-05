-- Prove2me | solution 1 for GlobalTheory.HTLat.Point.dlogTv_weilChar_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:38.689883+00:00
-- url     : https://prove2.me/submissions/4a1ad170-c9ee-4966-9956-59f926513134

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_ed.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueIsAl
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsGenericPointHom
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLim
import Definitions.hex_91.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharacterExtAndExistsOfIntegralPoints
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Theorems.hex_e0.hex_45.Thm_GlobalTheory_HTLat_omegaAct_apply
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_HTLat_Point_toA_act
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_HTLat_weil_act
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HodgeTateImage_eq_lift
import Theorems.hex_6f.hex_8e.Thm_GlobalTheory_HodgeTateImage_isAl_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_b1.hex_d5.Thm_P2M_GlobalTheory_ExtensionTorsion_torsionHom___7b2405716da4
import Theorems.hex_1e.hex_0b.Thm_P2M_GlobalTheory_HodgeTateImage_lift___a6b2a1cebbed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateImage
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
attribute [instance] Point.grpG Point.commG Point.grpGt Point.commGt
open GlobalTheory.HTLat.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C]
namespace GlobalTheory.HTLat.Point
theorem _root_.solution (a : Λ) (t : P.T) :
    dlogTv (P.weilChar (P.actT a t)) = omegaAct P.oGt a (dlogTv (P.weilChar t)) := by
  have := P.oGt.hom (star a)
  have hχ : ∀ n, (P.weilChar (P.actT a t)).χ n =
      GlobalTheory.ExtensionTorsion.torsionHom (P.oGt.act (star a)) (p ^ n) ≫ (P.weilChar t).χ n := by
    intro n
    apply P.char_ext
    intro w
    rw [P.isWeilChar_weilChar (P.actT a t) n w, ← Category.assoc,
      P.isWeilChar_weilChar t n (w ≫ GlobalTheory.ExtensionTorsion.torsionHom (P.oGt.act (star a)) (p ^ n)),
      Category.assoc, GlobalTheory.ExtensionTorsion.torsionHom_ι, ← Category.assoc, P.toA_act,
      weil_act P.oA (one_le_ppow p n) (star a) (P.toA_pow w) (t.lev_pow n), star_star]
    rfl
  refine (eq_dlogTv ((GlobalTheory.HodgeTateImage.isAl_iff _ _).2 fun x n R _ _ hR => ?_)).symm
  rw [omegaAct_apply, (GlobalTheory.HodgeTateImage.isAl_iff _ _).1 (isAl_dlogTv (P.weilChar t)) _ n R hR]
  have hl : GlobalTheory.HodgeTateImage.lift hR x ≫ GlobalTheory.ExtensionTorsion.torsionHom (P.oGt.act (star a)) (p ^ n) =
      GlobalTheory.HodgeTateImage.lift hR (AvDefs.lieAct P.Gt P.oGt (star a) x) := by
    apply GlobalTheory.HodgeTateImage.eq_lift
    rw [Category.assoc, GlobalTheory.ExtensionTorsion.torsionHom_ι, ← Category.assoc, GlobalTheory.HodgeTateImage.lift_ι]
    unfold GlobalTheory.HodgeTateImage.bc
    rw [Category.assoc]
    rfl
  unfold GlobalTheory.HodgeTateImage.unitAt
  rw [hχ n, ← Category.assoc, hl]
end GlobalTheory.HTLat.Point
