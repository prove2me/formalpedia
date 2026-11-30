-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_prodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:07:38.628468+00:00
-- url     : https://prove2.me/submissions/fcb8730b-91d1-4254-83f2-357531a3d821

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_FrameMove_prod_ext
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
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.UT
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
open GlobalTheory.ConstFam
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A']
  {φ : A'.left ⟶ A.left} {T : Over S} {T' : Over S'} {h : T'.left ⟶ T.left} {x : T ⟶ A} {x' : T' ⟶ A'}
namespace GlobalTheory.FrameMove
theorem _root_.solution (gp : IsGrpPullback A' A f φ) (hh : h ≫ T.hom = T'.hom ≫ f) :
    ∃ H : (T' ⊗ A').left ⟶ (T ⊗ A).left, (snd T' A').left ≫ φ = H ≫ (snd T A).left ∧
      ∀ (x : T ⟶ A) (x' : T' ⟶ A'), x'.left ≫ φ = h ≫ x.left →
        (ptSecT A' x').left ≫ H = h ≫ (ptSecT A x).left := by
  let ρ : Over.mk ((T' ⊗ A').hom ≫ f) ⟶ T := Over.homMk ((fst T' A').left ≫ h) (by
    show ((fst T' A').left ≫ h) ≫ T.hom = (T' ⊗ A').hom ≫ f
    rw [Category.assoc, hh, ← Category.assoc, Over.w])
  have h₁ : (lift ρ (pushHom gp _ (snd T' A'))).left ≫ (fst T A).left = (fst T' A').left ≫ h :=
    congrArg (fun q => q.left) (lift_fst ρ (pushHom gp _ (snd T' A')))
  have h₂ : (lift ρ (pushHom gp _ (snd T' A'))).left ≫ (snd T A).left = (snd T' A').left ≫ φ :=
    congrArg (fun q => q.left) (lift_snd ρ (pushHom gp _ (snd T' A')))
  obtain ⟨H, h₁, h₂⟩ : ∃ H : (T' ⊗ A').left ⟶ (T ⊗ A).left, H ≫ (fst T A).left = (fst T' A').left ≫ h ∧
    H ≫ (snd T A).left = (snd T' A').left ≫ φ := ⟨_, h₁, h₂⟩
  refine ⟨H, h₂.symm, fun x x' hx => prod_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, ptSecT, ptSecT,
      lift_fst, lift_fst, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, ptSecT, ptSecT,
      lift_snd, lift_snd, hx]
end GlobalTheory.FrameMove
