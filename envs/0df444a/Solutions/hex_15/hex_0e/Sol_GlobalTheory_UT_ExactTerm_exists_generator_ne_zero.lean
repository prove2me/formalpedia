-- Prove2me | solution 1 for GlobalTheory.UT.ExactTerm.exists_generator_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:12:06.653124+00:00
-- url     : https://prove2.me/submissions/023db551-2101-4986-a2d4-75c08511d07e

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_14.hex_f4.Thm_GlobalTheory_VVRank_isPullSec_pullS
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_VVRank_sv_pullS
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ExactTerm
open GlobalTheory.ThetaPtMove
namespace GlobalTheory.UT.ExactTerm
theorem _root_.solution (hS : SecBaseChangeSt) {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (P : PolAV (Spec (CommRingCat.of R))) :
    ∃ β : LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => 𝟙 P.A.left) (fun _ => 1)),
      (∀ s : LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => 𝟙 P.A.left) (fun _ => 1)), ∃ c : R,
        ∀ (Z : Scheme.{0}) (r : Z ⟶ P.A.left) (z : Z) (J), Good P.L z J →
          sval s r z J = Geo.Tor.cst (r ≫ P.A.hom) z c * sval β r z J) ∧
      ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
        ∃ th : LB.Sec (LPow P.A P.L 1 (Over.mk t)), SecM.ofSec P.A th ≠ 0 ∧
          ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk t ⊗ P.A).left) (z : Z) (J), Good P.L z J →
            VVRank.sv P.A th r z J = sval β (r ≫ (snd (Over.mk t) P.A).left) z J := by
  obtain ⟨U, hU, b, hb⟩ := hS (Spec (CommRingCat.of R)) P 1 le_rfl (closedPoint R)
  obtain rfl : U = ⊤ := eq_top_of_closedPoint_mem U hU
  have hq : Unique (Fin (1 ^ P.g)) := by rw [one_pow]; infer_instance
  let i₀ : Spec (CommRingCat.of R) ⟶ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).left :=
    (Spec (CommRingCat.of R)).topIso.inv
  have hi : i₀ ≫ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).hom = 𝟙 _ := by
    show (Spec (CommRingCat.of R)).topIso.inv ≫ (Scheme.Opens.ι ⊤ ≫ 𝟙 _) = 𝟙 _
    rw [Category.comp_id]
    exact (Spec (CommRingCat.of R)).topIso.inv_hom_id
  have hi' : (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).hom ≫ i₀ = 𝟙 _ := by
    show (Scheme.Opens.ι ⊤ ≫ 𝟙 _) ≫ (Spec (CommRingCat.of R)).topIso.inv = 𝟙 _
    rw [Category.comp_id]
    exact (Spec (CommRingCat.of R)).topIso.hom_inv_id
  let u : P.A ⟶ overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤ :=
    Over.homMk (P.A.hom ≫ i₀) (by rw [Category.assoc, hi, Category.comp_id])
  have uniq : ∀ {T : Over (Spec (CommRingCat.of R))} (p q : T ⟶ overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤),
      p = q := fun p q => Over.OverMorphism.ext (by
    rw [← Category.comp_id p.left, ← Category.comp_id q.left, ← hi', ← Category.assoc, ← Category.assoc, Over.w p,
      Over.w q])
  let β : LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => 𝟙 P.A.left) (fun _ => 1)) :=
    VVRank.pullTo (φ := fun _ : Fin 1 => (snd (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤) P.A).left)
      (ε := fun _ => 1) (b hq.default) (lift u (𝟙 P.A)).left
      (fun _ => congrArg (fun q => q.left) (lift_snd u (𝟙 P.A)))
  have key : ∀ (R' : Type) [CommRing R'] (t : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)),
      ∃ th : LB.Sec (LPow P.A P.L 1 (Over.mk t)),
        (∀ r : Γ((Over.mk t).left, ⊤), r • (SecM.ofSec P.A th : SecM P.A P.L 1 (Over.mk t)) = 0 → r = 0) ∧
        (∀ s : SecM P.A P.L 1 (Over.mk t), ∃ r : Γ((Over.mk t).left, ⊤), r • SecM.ofSec P.A th = s) ∧
        ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk t ⊗ P.A).left) (z : Z) (J), Good P.L z J →
          VVRank.sv P.A th r z J = sval β (r ≫ (snd (Over.mk t) P.A).left) z J := by
    intro R' _ t
    obtain ⟨t', rfl⟩ : ∃ t' : Spec (CommRingCat.of R') ⟶ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).left,
        t' ≫ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).hom = t :=
      ⟨t ≫ i₀, by rw [Category.assoc, hi, Category.comp_id]⟩
    obtain ⟨hli, hsp⟩ := hb R' t' (fun i => VVRank.pullS P.A _ (homAt t') (b i)) fun i =>
      VVRank.isPullSec_pullS _ _ _ _
    refine ⟨VVRank.pullS P.A _ (homAt t') (b hq.default), fun r hr => ?_, fun s => ?_, fun Z r z J hJ => ?_⟩
    · exact Fintype.linearIndependent_iff.1 hli (fun _ => r) (by rw [Fintype.sum_unique]; exact hr) hq.default
    · rw [Set.range_unique] at hsp
      exact Submodule.mem_span_singleton.1 (hsp.ge Submodule.mem_top)
    · have e : homAt t' ▷ P.A = snd (baseAt t') P.A ≫ lift u (𝟙 P.A) :=
        CartesianMonoidalCategory.hom_ext _ _ (uniq _ _) (by
          rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
      refine (VVRank.sv_pullS P.A _ (homAt t') _ r z hJ).trans (Eq.trans ?_ (VVRank.sval_pullTo _ _ _ _ z hJ).symm)
      rw [e, Over.comp_left, Category.assoc]
  refine ⟨β, fun s => ?_, fun K _ t => ?_⟩
  · obtain ⟨th, -, hsp, hv⟩ := key R (𝟙 _)
    obtain ⟨c, hc⟩ := hsp (SecM.ofSec P.A (VVRank.pullTo (φ' := fun _ : Fin 1 => (snd (Over.mk (𝟙 _)) P.A).left) s
      (snd (Over.mk (𝟙 _)) P.A).left fun _ => Category.comp_id _))
    obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 c
    refine ⟨c, fun Z r z J hJ => ?_⟩
    let u' : P.A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R))) := Over.homMk P.A.hom (Category.comp_id _)
    have e₁ : (r ≫ (lift u' (𝟙 P.A)).left) ≫ (snd (Over.mk (𝟙 _)) P.A).left = r := by
      rw [Category.assoc, ← Over.comp_left, lift_snd]; exact Category.comp_id _
    have e₂ : (r ≫ (lift u' (𝟙 P.A)).left) ≫ (fst (Over.mk (𝟙 _)) P.A).left = r ≫ P.A.hom := by
      rw [Category.assoc, ← Over.comp_left, lift_fst]; rfl
    have q := (congrArg (fun w => ThetaAct.sv w (r ≫ (lift u' (𝟙 P.A)).left) z J) hc).symm.trans
      (ThetaAct.sv_smul _ _ _ z hJ)
    have q₁ := (VVRank.sval_pullTo s _ (fun _ => Category.comp_id _) _ z hJ).symm.trans
      (q.trans (congrArg₂ (· * ·) rfl (hv Z _ z J hJ)))
    rw [e₁, e₂] at q₁
    exact q₁
  · obtain ⟨th, hli, -, hv⟩ := key K t
    refine ⟨th, fun e => ?_, hv⟩
    have h1 := hli 1 (by rw [e, smul_zero])
    have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom h1
    exact one_ne_zero ((map_one _).symm.trans (h2.trans (map_zero _)))
end GlobalTheory.UT.ExactTerm
