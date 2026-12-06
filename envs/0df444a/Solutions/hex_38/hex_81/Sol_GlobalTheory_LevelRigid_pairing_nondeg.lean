-- Prove2me | solution 1 for GlobalTheory.LevelRigid.pairing_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:42.715896+00:00
-- url     : https://prove2.me/submissions/04b94bb9-325d-4221-96c3-c7518a23c351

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
import Theorems.hex_79.hex_fe.Thm_GlobalTheory_LevelRigid_pairing_weilMove
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
theorem solution (hW : Out.WeilSt) (hND : Out.WeilNondegSt) (hBC : Out.PolBaseChangeSt)
    {S : Scheme.{0}} (B : Out.PolAV S) (F : Type) [Field F] [IsAlgClosed F]
    (t : Spec (CommRingCat.of F) ⟶ S) (n : ℕ) (hn : (n : F) ≠ 0) (u : Over.mk t ⟶ B.A)
    (hu : u ^ n = 1) (h : ∀ z : Over.mk t ⟶ B.A, z ^ n = 1 → Out.WeilIs B.A B.L n u z 1) : u = 1 := by
  obtain ⟨P', g, hg, -, hmul, tw, htw⟩ := hBC S (Spec (CommRingCat.of F)) t B
  obtain ⟨w, hw⟩ := LBIso.symm ⟨tw, htw⟩
  have hp : IsGrpPullback P'.A B.A t g := ⟨hg, fun T x y x₀ y₀ hx hy => by
    rw [show x₀ = Out.toBase hg.w x from Over.OverMorphism.ext hx,
      show y₀ = Out.toBase hg.w y from Over.OverMorphism.ext hy, ← hmul]
    rfl⟩
  let i : Over.mk ((Out.baseOver (Spec (CommRingCat.of F))).hom ≫ t) ⟶ Over.mk t :=
    Over.homMk (𝟙 _) (by simp)
  have hi : ∀ a b : Over.mk t ⟶ B.A, i ≫ a = i ≫ b → a = b := fun a b hab => by
    apply Over.OverMorphism.ext
    have := congrArg CommaMorphism.left hab
    simpa [i] using this
  have tb1 : Out.toBase hg.w (1 : Out.baseOver _ ⟶ P'.A) = 1 := by
    have e := hmul (Out.baseOver _) 1 1
    rw [_root_.one_mul] at e
    exact mul_left_cancel (a := Out.toBase hg.w (1 : Out.baseOver _ ⟶ P'.A)) (by rw [_root_.mul_one]; exact e.symm)
  have tbpow : ∀ (z : Out.baseOver _ ⟶ P'.A) (m : ℕ), Out.toBase hg.w (z ^ m) = Out.toBase hg.w z ^ m := by
    intro z m
    induction m with
    | zero => rw [pow_zero, pow_zero, tb1]
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  let push : (Out.baseOver (Spec (CommRingCat.of F)) ⟶ P'.A) → (Over.mk t ⟶ B.A) := fun z =>
    Over.homMk (z.left ≫ g) (by
      show (z.left ≫ g) ≫ B.A.hom = t
      rw [Category.assoc, hg.w, ← Category.assoc, Over.w z]; simp)
  have tbpush : ∀ z, Out.toBase hg.w z = i ≫ push z := fun z =>
    Over.OverMorphism.ext (by simp [i, push, Out.toBase])
  have pinj : ∀ a b : Out.baseOver (Spec (CommRingCat.of F)) ⟶ P'.A, a.left ≫ g = b.left ≫ g → a = b :=
    fun a b hab => Over.OverMorphism.ext (hg.hom_ext hab (by rw [Over.w a, Over.w b]))
  let u' : Out.baseOver (Spec (CommRingCat.of F)) ⟶ P'.A :=
    Over.homMk (hg.lift u.left (𝟙 _) (by rw [Over.w u]; simp)) (hg.lift_snd _ _ _)
  have hu'g : u'.left ≫ g = u.left := hg.lift_fst _ _ _
  have hpu : push u' = u := Over.OverMorphism.ext hu'g
  have hu' : u' ^ n = 1 := by
    apply pinj
    have e : Out.toBase hg.w (u' ^ n) = Out.toBase hg.w 1 := by
      rw [tbpow, tb1, tbpush, hpu, ← MonObj.comp_pow, hu, MonObj.comp_one]
    exact congrArg CommaMorphism.left e
  have hall : ∀ y' : Out.baseOver (Spec (CommRingCat.of F)) ⟶ P'.A, y' ^ n = 1 →
      Out.WeilIs P'.A P'.L n u' y' 1 := by
    intro y' hy'
    have hy : push y' ^ n = 1 := by
      apply hi
      rw [MonObj.comp_pow, ← tbpush, ← tbpow, hy', tb1, MonObj.comp_one]
    exact pairing_weilMove hW inferInstance B.isLB P' hp w hw (tS := 𝟙 _) (t₀ := t) (Category.id_comp t).symm n
      u' y' hu' hy' u (push y') hu'g.symm rfl 1 (h _ hy)
  have h1 := hND F P' n hn u' hu' hall
  apply hi
  rw [← hpu, ← tbpush, h1, tb1, MonObj.comp_one]
