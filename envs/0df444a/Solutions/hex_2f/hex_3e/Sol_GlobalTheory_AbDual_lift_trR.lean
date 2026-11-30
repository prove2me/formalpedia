-- Prove2me | solution 1 for GlobalTheory.AbDual.lift_trR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:00:55.641931+00:00
-- url     : https://prove2.me/submissions/8e0557c3-5e7c-4d84-af1e-c41098910d9c

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_cf.hex_4a.Thm_GlobalTheory_AbDual_left_ext
import Theorems.hex_88.hex_bf.Thm_GlobalTheory_AbDual_liftPt_left
import Theorems.hex_13.hex_81.Thm_GlobalTheory_AbDual_lift_left_fst
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_AbDual_lift_left_snd
import Theorems.hex_7d.hex_3e.Thm_GlobalTheory_AbDual_trR_fst
import Theorems.hex_47.hex_84.Thm_GlobalTheory_AbDual_trR_snd
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AbDual.lift_left_fst
attribute [reassoc] GlobalTheory.AbDual.lift_left_snd
attribute [reassoc] GlobalTheory.AbDual.trR_fst
attribute [reassoc] GlobalTheory.AbDual.trR_snd

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}
namespace GlobalTheory.AbDual
theorem _root_.solution (hf : IsGrpPullback A' A b f) (T : Over S') {Y : Over S} (a₀ : Y ⟶ A)
    (t₀ : Y ⟶ Over.mk (T.hom ≫ b)) :
    (lift a₀ t₀).left ≫ (trR hf T).left = (lift (liftPt hf (t₀.left ≫ T.hom) a₀.left
      (by rw [Over.w a₀, Category.assoc]; exact (Over.w t₀).symm))
      (Over.homMk t₀.left rfl : Over.mk (t₀.left ≫ T.hom) ⟶ T)).left := by
  apply left_ext
  · rw [lift_left_fst]
    apply hf.1.hom_ext
    · rw [Category.assoc, Category.assoc, trR_fst, lift_left_fst, liftPt_left]
    · rw [Category.assoc, Category.assoc, Over.w (fst A' T), ← Over.w (snd A' T), trR_snd_assoc,
        lift_left_snd_assoc]
      exact (Over.w (liftPt hf _ _ _)).symm
  · rw [Category.assoc, trR_snd, lift_left_snd, lift_left_snd]
    rfl
end GlobalTheory.AbDual
