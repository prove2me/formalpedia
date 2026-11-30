-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.kTriv_matLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:50.824702+00:00
-- url     : https://prove2.me/submissions/458cb358-0197-42c9-8937-9b235d728c51

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_df.hex_ae.Thm_GlobalTheory_MatrixBundle_form_single_right
import Theorems.hex_31.hex_83.Thm_GlobalTheory_MatrixBundle_eq_one_of_unimodular
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_MatrixBundle_coord_one
import Theorems.hex_96.hex_11.Thm_GlobalTheory_MatrixBundle_lam_matLB
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_CommutatorPairing_lift_translPt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (hu : ∀ (T : Over S) (y : Fin n → (T ⟶ A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u)
    (hW : (W + W.transpose).det = 1)
    (hnd : ∀ (T : Over S) (x : T ⟶ A), (∃ t : (P.pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) → x = 1) :
    Out.KTriv G (matLB P pr W) := by
  have h := LB.isLB_linComb hP (fun uv : Fin n × Fin n => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
  intro R _ t x hx
  have key : ∀ v, ∏ u, coord pr x u ^ (W + W.transpose) u v = 1 := fun v => by
    choose V hV c hc using hx
    let 𝒰 : (Spec (CommRingCat.of R)).OpenCover := Scheme.Cover.mkOfCovers _ (fun p => (V p).toScheme) (fun p => (V p).ι)
      (fun p => ⟨p, ⟨p, hV p⟩, rfl⟩) (fun _ => inferInstance)
    refine Over.OverMorphism.ext (𝒰.hom_ext _ _ fun p => ?_)
    let i : Out.overRes (T := Over.mk t) (V p) ⟶ Over.mk t := Out.overResι (T := Over.mk t) (V p)
    have hd : (Out.translDiff G (matLB P pr W) x).IsLB := LB.isLB_linComb h _ _
    have c₀ := (cls_eq_zero_iff (pull_isLB hd _)).2 ⟨c p, hc p⟩
    have loc : ∀ (Z : Over S) (r : Z ⟶ Out.overRes (T := Over.mk t) (V p)) (a : Z ⟶ G),
        pull ((r ≫ i ≫ x) * a).left (cls _ h) - pull a.left (cls _ h) = 0 := fun Z r a => by
      have hr : Set.range (lift (r ≫ i) a).left ⊆ Set.range ((fst (Over.mk t) G).left ⁻¹ᵁ V p).ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        have e : (lift (r ≫ i) a ≫ fst (Over.mk t) G).left z = (r ≫ i).left z := by rw [lift_fst]
        have m : (r ≫ i).left z ∈ V p := (r.left z).2
        exact (congrArg (· ∈ V p) e).mpr m
      have c₁ := congrArg (pull (IsOpenImmersion.lift _ _ hr)) c₀
      rw [cls_pull hd, ← pull_comp, IsOpenImmersion.lift_fac, map_zero] at c₁
      replace c₁ := (congrArg _ (cls_linComb h _ _ hd)).symm.trans c₁
      rw [Fin.sum_univ_two] at c₁
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, map_add, map_neg, ← pull_comp,
        ← Over.comp_left, lift_snd] at c₁
      rw [show lift (r ≫ i) a ≫ lift (fst (Over.mk t) G ≫ x) (snd (Over.mk t) G) ≫ μ = (r ≫ i ≫ x) * a from
        (CommutatorPairing.lift_translPt x (r ≫ i) a).trans (by rw [Category.assoc])] at c₁
      rw [sub_eq_add_neg]
      exact c₁
    obtain ⟨a, ha, -⟩ := hu (A ⊗ Out.overRes (T := Over.mk t) (V p)) (Pi.mulSingle v (fst _ _))
    have l₁ := loc _ (snd A _) a
    have l₂ := loc _ (snd A _) 1
    rw [_root_.mul_one] at l₂
    have l₃ := lam_matLB hP hb hpr h (snd A _ ≫ i ≫ x) a
    have ha' : coord pr a = _ := funext ha
    rw [lam, ha',
      form_single_right (hb.mul _) (hb.symm _), sub_eq_zero.1 l₁, sub_eq_zero.1 l₂] at l₃
    let F : (Over.mk t ⟶ A) →* (A ⊗ Out.overRes (T := Over.mk t) (V p) ⟶ A) :=
      MonoidHom.mk' (fun z => snd A _ ≫ i ≫ z) fun x y => by simp only [MonObj.comp_mul]
    have e : ∏ u, coord pr (snd A _ ≫ i ≫ x) u ^ (W + W.transpose) u v =
        snd A _ ≫ i ≫ ∏ u, coord pr x u ^ (W + W.transpose) u v := by
      refine Eq.trans ?_ (map_prod F _ _).symm
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [map_zpow]
      simp only [coord, Category.assoc]
      rfl
    rw [e] at l₃
    have l₄ := hnd _ (i ≫ ∏ u, coord pr x u ^ (W + W.transpose) u v)
      ((cls_eq_zero_iff (pull_isLB hP _)).1 (l₃.symm.trans (by abel)))
    exact congrArg CommaMorphism.left (l₄.trans (MonObj.comp_one i).symm)
  refine (hu _ 1).unique (fun u => eq_one_of_unimodular hW (coord pr x) key u) fun u => ?_
  exact congrFun (coord_one hpr) u
end GlobalTheory.MatrixBundle
