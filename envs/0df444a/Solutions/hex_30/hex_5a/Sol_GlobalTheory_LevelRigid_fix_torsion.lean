-- Prove2me | solution 1 for GlobalTheory.LevelRigid.fix_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:17:21.367694+00:00
-- url     : https://prove2.me/submissions/430e7350-6a12-4809-bbdd-c9d2e0fc039e

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_e8.hex_3c.Thm_GlobalTheory_LevelRigid_over_ext_of_points
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open MonObj
set_option maxHeartbeats 1600000
namespace GlobalTheory.LevelRigid
theorem _root_.solution (hMul : Out.MulNSt) {F : Type} [Field F] [IsAlgClosed F] (P : Out.PolAV (Spec (CommRingCat.of F)))
    (M : ℕ) (hM1 : 1 ≤ M) (hM : (M : F) ≠ 0) (σ : P.A ⟶ P.A) [IsMonHom σ]
    (hσ : ∀ x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ P.A, x ^ M = 1 → x ≫ σ = x)
    (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ P.A) (hx : x ^ M = 1) : x ≫ σ = x := by
  obtain ⟨-, -, -, het, -⟩ := hMul _ P M hM1
  have hunit : IsUnit ((M : ℕ) : Γ(Spec (CommRingCat.of F), ⊤)) := by
    have e := (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv
    have : IsUnit (e.symm (M : F)) := (isUnit_iff_ne_zero.2 hM).map e.symm
    rwa [map_natCast] at this
  have : Etale (Out.mulA P.A M).left := het hunit
  have hpow : ∀ {Z : Over (Spec (CommRingCat.of F))} (z : Z ⟶ P.A), z ^ M = z ≫ Out.mulA P.A M := fun z =>
    (congrArg (· ^ M) (Category.comp_id z).symm).trans (MonObj.comp_pow (𝟙 P.A) M z).symm
  have hcomm : σ ≫ Out.mulA P.A M = Out.mulA P.A M ≫ σ := by
    rw [← hpow, Out.mulA, MonObj.pow_comp, Category.id_comp]
  let m := (Out.mulA P.A M).left
  let e := (η[P.A]).left
  let K : Over (Spec (CommRingCat.of F)) := Over.mk (show pullback m e ⟶ Spec (CommRingCat.of F) from pullback.snd m e)
  have hw : pullback.fst m e ≫ P.A.hom = pullback.snd m e := by
    rw [← Over.w (Out.mulA P.A M), ← Category.assoc, pullback.condition, Category.assoc, Over.w η[P.A]]
    exact Category.comp_id _
  have hσm : (pullback.fst m e ≫ σ.left) ≫ m = pullback.snd m e ≫ e := by
    have h1 : σ.left ≫ m = m ≫ σ.left := congrArg CommaMorphism.left hcomm
    have h2 : e ≫ σ.left = e := congrArg CommaMorphism.left (IsMonHom.one_hom σ)
    rw [Category.assoc, h1, ← Category.assoc, pullback.condition, Category.assoc, h2]
  let τ : K ⟶ K := Over.homMk (pullback.lift _ _ hσm) (pullback.lift_snd _ _ _)
  have hKe : Etale K.hom := by show Etale (pullback.snd m e); infer_instance
  have : LocallyOfFinitePresentation K.hom := inferInstance
  have : LocallyOfFiniteType K.hom := inferInstance
  have : FormallyUnramified K.hom := inferInstance
  have hτ : τ = 𝟙 K := by
    refine over_ext_of_points τ (𝟙 K) fun p => ?_
    rw [Category.comp_id]
    ext1
    apply pullback.hom_ext
    · show p.left ≫ pullback.lift _ _ hσm ≫ pullback.fst m e = p.left ≫ pullback.fst m e
      rw [pullback.lift_fst]
      have hp1 : p.left ≫ pullback.snd m e = 𝟙 _ := Over.w p
      let q : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ P.A := Over.homMk (p.left ≫ pullback.fst m e) (by
        rw [Category.assoc, hw, hp1]; rfl)
      have hq : q ^ M = 1 := by
        rw [hpow]
        ext1
        show (p.left ≫ pullback.fst m e) ≫ m = (toUnit _ ≫ η[P.A]).left
        rw [Category.assoc, pullback.condition, ← Category.assoc, hp1, Category.id_comp, Over.comp_left]
        have : toUnit (𝟙_ (Over (Spec (CommRingCat.of F)))) = 𝟙 _ := Subsingleton.elim _ _
        rw [this, Over.id_left, Category.id_comp]
      have := congrArg CommaMorphism.left (hσ q hq)
      rw [← Category.assoc]
      exact this
    · show p.left ≫ pullback.lift _ _ hσm ≫ pullback.snd m e = p.left ≫ pullback.snd m e
      rw [pullback.lift_snd]
  have hxm : x.left ≫ m = T.hom ≫ e := by
    have := congrArg CommaMorphism.left ((hpow x).symm.trans hx)
    exact this
  let κ : T ⟶ K := Over.homMk (pullback.lift x.left T.hom hxm) (pullback.lift_snd _ _ _)
  have hτl : pullback.lift _ _ hσm = 𝟙 _ := congrArg CommaMorphism.left hτ
  ext1
  show x.left ≫ σ.left = x.left
  have k1 : x.left = κ.left ≫ pullback.fst m e := (pullback.lift_fst _ _ _).symm
  rw [k1, Category.assoc, ← pullback.lift_fst (pullback.fst m e ≫ σ.left) (pullback.snd m e) hσm, hτl,
    Category.id_comp]
end GlobalTheory.LevelRigid
