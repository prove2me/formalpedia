-- Prove2me | solution 1 for GlobalTheory.level_eq_of_pow_eq_of_hasTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:16.424472+00:00
-- url     : https://prove2.me/submissions/88e458e5-2520-49f2-b4dd-f0611bbfe14d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_LevelSquare_linComb_pow
import Theorems.hex_ee.hex_5e.Thm_GlobalTheory_LevelSquare_eq_of_isThetaPt
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_43.hex_54.Thm_GlobalTheory_EmbPull_isGenSec_pullS
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_8e.Thm_GlobalTheory_ThetaCoord_isGenSec_pullS
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_of_subsingleton
import Theorems.hex_51.hex_f1.Thm_GlobalTheory_ThetaPtMove_isGenSec_pullS
import Theorems.hex_79.hex_9c.Thm_GlobalTheory_ThetaPtMove_isThetaPtOver_move
import Theorems.hex_2d.hex_c9.Thm_GlobalTheory_ThetaPtMove_over_iff
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ThetaPtMove_over_pow
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_VVRank_linComb_pow
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_coset_of_hasTh
import Theorems.hex_b2.hex_17.Thm_P2M_GlobalTheory_weilIs_grpPullback_of_comm__fc3df3d8c17a
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory
open LevelSquare ThetaPtMove
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g n j : ℕ) (J : Type), n.Prime → Odd n → 2 ≤ j → ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (K : Type) [Field K] [IsAlgClosed K] (s : Sp K ⟶ Sp o) (t t' : TObj g ((n ^ j) ^ 2) J b s) (φ : t'.A.left ⟶ t.A.left) (v : Ix g ((n ^ j) ^ 2) → K), IsGrpPullback t'.A t.A (𝟙 _) φ → LBIso t'.L (t.L.pull φ) → (∀ i, (t'.pt i ^ n ^ j).left ≫ φ = (t.pt i ^ n ^ j).left) → t.HasTh (𝟙 _) v → t'.HasTh (𝟙 _) v → ∀ i, (t'.pt i).left ≫ φ = (t.pt i).left := by
  intro hLaw hLaw₂ g n j J hp hn hj o _ b K _ _ s t t' φ v hφ hw hk H H'
  have hc := GlobalTheory.coset_of_hasTh hLaw hLaw₂ o g (n ^ j) J b _ s t n K (𝟙 _) v ⊥ hp.two_le (dvd_pow_self n (by omega)) H
    Ideal.isPrime_bot
  have := t.ab.comm
  have := t'.ab.comm
  have : NeZero ((n ^ j) ^ 2) := ⟨pow_ne_zero _ (pow_ne_zero _ hn.pos.ne')⟩
  let B := Out.baseOver (Sp K)
  have : Subsingleton B.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : Nonempty B.left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hid : ∀ (A : Over (Sp K)) h (x : Out.baseOver (Sp K) ⟶ A),
      (Over.homMk (𝟙 (Sp K)) h : Over.mk (𝟙 (Sp K)) ⟶ Out.baseOver (Sp K)) ≫ x = x := fun _ _ x => Category.id_comp x
  have hτ : 𝟙 B.left ≫ B.hom = B.hom ≫ 𝟙 _ := (Category.id_comp _).trans (Category.comp_id _).symm
  have inj : ∀ {x y : B ⟶ t'.A}, x.left ≫ φ = y.left ≫ φ → x = y := fun h =>
    Over.OverMorphism.ext (hφ.1.hom_ext h (by rw [Over.w, Over.w]))
  have ex : ∀ x₀ : B ⟶ t.A, ∃ x : B ⟶ t'.A, 𝟙 B.left ≫ x₀.left = x.left ≫ φ := fun x₀ =>
    ⟨Over.homMk (hφ.1.lift x₀.left B.hom ((Over.w x₀).trans (Category.comp_id _).symm)) (hφ.1.lift_snd _ _ _),
      (Category.id_comp _).trans (hφ.1.lift_fst _ _ _).symm⟩
  choose z hz using fun i => ex (t.pt i)
  have hzN : ∀ i, z i ^ (n ^ j) ^ 2 = 1 := fun i => inj ((over_pow hφ _ hτ (hz i) _).symm.trans
    ((congrArg (fun y : B ⟶ t.A => 𝟙 B.left ≫ y.left) (t.torsion i)).trans (over_one hφ _ hτ)))
  have hlab : ∀ a : Ix g ((n ^ j) ^ 2),
      𝟙 B.left ≫ (t.lab a).left = (Out.linComb z fun i => (a i).val).left ≫ φ := fun a =>
    (over_iff hφ _ hτ _ _).2 (by
      rw [TObj.lab, Out.linComb, Out.linComb, List.prod_ofFn, List.prod_ofFn, map_prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, (over_iff hφ _ hτ _ _).1 (hz i)])
  unfold TObj.HasTh at H H'
  simp only [hid] at H H'
  have Hz : Out.IsThetaPtOver t'.pol (n ^ j) (fun a : Ix g ((n ^ j) ^ 2) => Out.linComb z fun i => (a i).val) _ :=
    isThetaPtOver_move (P₀ := t.pol) (P := t'.pol) (𝟙 B.left) hφ hw (B := B) (𝟙 _) (𝟙 B) (Category.id_comp _) hτ
      (fun _ => ThetaCoord.isGenSec_pullS t.isLB _ _ (Category.id_comp _)) hlab
      (fun a => linComb_pow hzN _)
      (ThetaCoord.isThetaPtOver_of_subsingleton _ H)
  have key : t'.pt = z := eq_of_isThetaPt hLaw hn hj t'.pol t'.torsion hzN
    (fun i => inj ((hk i).trans ((Category.id_comp _).symm.trans (over_pow hφ _ hτ (hz i) _))))
    (fun x hx => (t'.bij K (𝟙 _) x hx).exists.imp fun c h =>
      (congrArg (Out.linComb · _) (funext fun i => hid _ _ _)).symm.trans h)
    (fun i i' => ⟨_, t'.pairing i i', by
      let U : Over.mk (B.hom ≫ 𝟙 _) ⟶ B := Over.homMk (𝟙 _) hτ
      exact (weilIs_grpPullback_of_comm' _ _ _ _ _ _ _ _ t.isLB t'.isLB hφ hw B _ _ _ (U ≫ t.pt i) (U ≫ t.pt i') _
        (hz i) (hz i')).2 (CommPairing.weilIs_pull hLaw.globalFns t.ab t.isLB U (t.pairing i i'))⟩)
    H' Hz
    (fun a => (hc a).imp fun c h h₀ => h ((Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
      (h₀.trans (map_zero _).symm)))
  intro i
  rw [key, ← hz, Category.id_comp]
end GlobalTheory
