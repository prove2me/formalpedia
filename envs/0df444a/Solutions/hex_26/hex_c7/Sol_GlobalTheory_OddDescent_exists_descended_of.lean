-- Prove2me | solution 1 for GlobalTheory.OddDescent.exists_descended_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:33:06.199604+00:00
-- url     : https://prove2.me/submissions/28473088-8d2a-48ff-9051-b233584d4f68

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRigidifiedTwist
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PullInvClsOfFibres
import Theorems.hex_b3.hex_2d.Thm_GlobalTheory_OddDescent_dense_of_denseP
import Theorems.hex_a1.hex_41.Thm_GlobalTheory_OddDescent_mem_range_spMap
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_OddDescent_pow_left_comp
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_OddDescent_inv_left_comp
import Theorems.hex_9c.hex_f0.Thm_GlobalTheory_OddDescent_pull_inv_cls_of_sym
import Theorems.hex_d0.hex_9a.Thm_GlobalTheory_OddDescent_sym_of_pull_inv_cls
import Theorems.hex_10.hex_cc.Thm_GlobalTheory_OddDescent_eSec_inv
import Theorems.hex_8a.hex_ee.Thm_GlobalTheory_OddDescent_linComb_eq_prod
import Theorems.hex_3a.hex_35.Thm_GlobalTheory_OddDescent_comp_linComb
import Theorems.hex_97.hex_16.Thm_GlobalTheory_OddDescent_exists_torsionHom
import Theorems.hex_4f.hex_bc.Thm_GlobalTheory_OddDescent_comp_id_pow
import Theorems.hex_50.hex_a9.Thm_GlobalTheory_OddDescent_id_pow_inv
import Theorems.hex_e5.hex_2c.Thm_GlobalTheory_OddDescent_pull_inv_cls_of_fibres
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_a7.hex_d5.Thm_GlobalTheory_LinDescent_exists_descent_of_isReduced
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_db.hex_9b.Thm_GlobalTheory_RigidifyTwist_exists_rigidified_twist
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_abelianScheme_id_pow_finite_etale_surjective
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.OddDescent
open CechPic
namespace GlobalTheory.OddDescent
theorem _root_.solution (hsee : ∀ (R : Type) [CommRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (M N : LB A.left) (Sg : Set (Sp R)), IsAbelianScheme A → M.IsLB → Out.RelAmple A M → N.IsLB → Dense Sg → Out.Rigidified A N → (∀ p ∈ Sg, ∃ (K : Type) (_ : Field K) (x : Sp K ⟶ Sp R) (X : Scheme.{0}) (φ : X ⟶ A.left) (π : X ⟶ Sp K), p ∈ Set.range x ∧ IsPullback φ π A.hom x ∧ ∃ t : (N.pull φ).Gen, t.IsGen) → ∃ t : N.Gen, t.IsGen)
    (hlin : Out.Laws → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (m : ℕ) (M : LB A.left) (Sg : Set (Sp R)) (C : Type) [CommGroup C] (i : C →* (𝟙_ (Over (Sp R)) ⟶ A)), IsAbelianScheme A → Odd m → IsUnit (m : R) → M.IsLB → Out.Rigidified A M → Out.RelAmple A M → Dense Sg → (∀ c, i c ^ m = 1) → (∀ p ∈ Sg, ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : Sp K ⟶ Sp R) (Pl : Out.PolAV (Sp K)) (φ : Pl.A.left ⟶ A.left), p ∈ Set.range x ∧ IsGrpPullback Pl.A A x φ ∧ LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ)) → Out.Sym A M ∧ ∃ u : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 A.left, ((toUnit A ≫ i c) * 𝟙 A).left] ![1, -1]), (∀ c, (u c).IsGen) ∧ ∀ c c', LB.Gen.Corr M _ _ _ _ (u (c * c')) (LB.mulGen M _ _ _ _ (u c) (LB.pullGen M _ _ (u c') ((toUnit A ≫ i c) * 𝟙 A).left)))
    (hfa : Out.Laws → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N : LB P.A.left) (m : ℕ), Odd m → N.IsLB → LBIso (lbPow P.L (m ^ 2)) (N.pull ((𝟙 P.A) ^ m).left) → LBIso P.L (LB.LinComb N (K := Fin 2) ![𝟙 P.A.left, (GrpObj.inv : P.A ⟶ P.A).left] ![(1 - (m : ℤ)) / 2, ((m : ℤ) + 1) / 2]))
    (hcube : ∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) :
    Out.Laws → Out.Laws2 → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (g m : ℕ) (M : LB A.left) (pt : Fin (2 * g) → (𝟙_ (Over (Sp R)) ⟶ A)), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → Odd m → IsUnit (m : R) → M.IsLB → Out.RelAmple A M → (∀ i, pt i ^ m = 1) → (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Sp R) (y : Over.mk x ⟶ A), y ^ m = 1 → ∃! c : Ix g m, Out.linComb (fun i => toUnit (Over.mk x) ≫ pt i) (fun i => (c i).val) = y) → DenseP {q | ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : R →+* K) (Pl : Out.PolAV (Sp K)) (φ : Pl.A.left ⟶ A.left), RingHom.ker x = q ∧ IsGrpPullback Pl.A A (spMap x) φ ∧ LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ)} → ∃ L : LB A.left, L.IsLB ∧ Out.Rigidified A L ∧ Out.Sym A L ∧ Out.RelAmple A L ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : R →+* K) (Pl : Out.PolAV (Sp K)) (φ : Pl.A.left ⟶ A.left), IsGrpPullback Pl.A A (spMap x) φ → LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ) → LBIso Pl.L (L.pull φ) := by
  intro hL1 hL2 R _ _ _ A _ g m M pt hA hsm hm hmu hM hamp hpt hbas hdense
  have : IsCommMonObj A := hA.1
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hm
    omega
  have : NeZero m := ⟨hm0⟩
  have hSg := dense_of_denseP hdense
  obtain ⟨M', hM', hrig', -, hfld', hamp'⟩ := RigidifyTwist.exists_rigidified_twist (Sp R) A M hM
  have hampM' : Out.RelAmple A M' := hamp' hA.3 hamp
  have hLP : ∀ {K : Type} [Field K] (Pl : Out.PolAV (Sp K)) (n : ℕ), (lbPow Pl.L n).IsLB := by
    intro K _ Pl n
    exact isLB_lbPow Pl.7 n
  have hfM' : ∀ {K : Type} [Field K] (x : R →+* K) (Pl : Out.PolAV (Sp K)) (φ : Pl.A.left ⟶ A.left),
      IsGrpPullback Pl.A A (spMap x) φ → LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ) →
      pull φ (cls M' hM') = (m ^ 2) • cls Pl.L Pl.7 := by
    intro K _ x Pl φ hφ hiso
    rw [← cls_pull hM' φ (pull_isLB hM' φ),
      (cls_eq_iff (pull_isLB hM' φ) (pull_isLB hM φ)).2 (hfld' K (spMap x) Pl.A.left φ Pl.A.hom hφ.1.w),
      ← (cls_eq_iff (hLP Pl _) (pull_isLB hM φ)).2 hiso, cls_lbPow Pl.7]
  have hsymc : pull (GrpObj.inv : A ⟶ A).left (cls M' hM') = cls M' hM' := by
    refine pull_inv_cls_of_fibres hsee A hA hM hamp hM' hSg ?_
    rintro p ⟨K, hK, hKa, x, Pl, φ, hker, hφ, hiso⟩
    refine ⟨K, hK, spMap x, Pl.A, inferInstance, φ, mem_range_spMap x p hker, hφ, ?_⟩
    rw [hfM' x Pl φ hφ hiso, map_nsmul, pull_inv_cls_of_sym Pl.A Pl.7 Pl.9]
  obtain ⟨i, hi1, hi2⟩ := exists_torsionHom pt hpt
  obtain ⟨-, u, hu, hcoc⟩ := hlin hL1 R A m M' _ _ i hA hm hmu hM' hrig' hampM' hSg hi2 (by
    rintro p ⟨K, hK, hKa, x, Pl, φ, hker, hφ, hiso⟩
    refine ⟨K, hK, hKa, spMap x, Pl, φ, mem_range_spMap x p hker, hφ, ?_⟩
    refine (cls_eq_iff (hLP Pl _) (pull_isLB hM' φ)).1 ?_
    rw [cls_pull hM' φ, hfM' x Pl φ hφ hiso, cls_lbPow Pl.7])
  have hmuΓ : IsUnit (m : Γ(Sp R, ⊤)) := by
    have h := hmu.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    rwa [map_natCast] at h
  obtain ⟨hmon, hfin, het, hsurj⟩ := abelianScheme_id_pow_finite_etale_surjective (Sp R) A m hA hmuΓ
  obtain ⟨N, hN, hMN⟩ := LinDescent.exists_descent_of_isReduced (Sp R) A A ((𝟙 A) ^ m) _ i M' hM' hmon hfin
    het hsurj (by
      intro k _ _ t
      have key : ∀ c, toUnit (Over.mk t) ≫ i c =
          Out.linComb (fun j => toUnit (Over.mk t) ≫ pt j) (fun j => (c.toAdd j).val) := by
        intro c
        rw [hi1 c, comp_linComb]
      refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun c hc => ?_⟩
      · rw [comp_id_pow] at hx
        obtain ⟨c, hc, -⟩ := hbas k t x hx
        exact ⟨Multiplicative.ofAdd c, by rw [key, toAdd_ofAdd]; exact hc.symm⟩
      · rintro ⟨c, rfl⟩
        rw [comp_id_pow, ← MonObj.comp_pow, hi2 c, MonObj.comp_one]
      · obtain ⟨c₀, -, huniq⟩ := hbas k t 1 (one_pow m)
        have e1 := huniq c.toAdd ((key c).symm.trans hc)
        have e0 := huniq 0 (by
          show Out.linComb _ _ = 1
          rw [linComb_eq_prod]
          simp)
        have e2 : c.toAdd = 0 := e1.trans e0.symm
        simpa using congrArg Multiplicative.ofAdd e2) u hu hcoc
  have hcM' : cls M' hM' = pull ((𝟙 A) ^ m).left (cls N hN) := by
    rw [(cls_eq_iff hM' (pull_isLB hN _)).2 hMN, cls_pull hN]
  have hab : (1 - (m : ℤ)) / 2 + ((m : ℤ) + 1) / 2 = 1 := by
    obtain ⟨k, rfl⟩ := hm
    push_cast
    omega
  have hL := LB.isLB_linComb hN ![𝟙 A.left, (GrpObj.inv : A ⟶ A).left] ![(1 - (m : ℤ)) / 2, ((m : ℤ) + 1) / 2]
  have hcL : ∀ {Y : Scheme.{0}} (r : Y ⟶ A.left), pull r (cls _ hL) =
      ((1 - (m : ℤ)) / 2) • pull r (cls N hN) +
        (((m : ℤ) + 1) / 2) • pull (r ≫ (GrpObj.inv : A ⟶ A).left) (cls N hN) := by
    intro Y r
    rw [cls_linComb hN, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pull_id, map_add, map_zsmul, ← pull_comp]
  have hfibc : ∀ {K : Type} [Field K] [IsAlgClosed K] (x : R →+* K) (Pl : Out.PolAV (Sp K))
      (φ : Pl.A.left ⟶ A.left), IsGrpPullback Pl.A A (spMap x) φ → LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ) →
      pull φ (cls _ hL) = cls Pl.L Pl.7 := by
    intro K _ _ x Pl φ hφ hiso
    have hNφ := pull_isLB hN φ
    have h2 : LBIso (lbPow Pl.L (m ^ 2)) ((N.pull φ).pull ((𝟙 Pl.A) ^ m).left) := by
      refine (cls_eq_iff (hLP Pl _) (pull_isLB hNφ _)).1 ?_
      rw [cls_lbPow Pl.7, cls_pull hNφ, cls_pull hN, ← pull_comp, pow_left_comp hφ, pull_comp, ← hcM',
        hfM' x Pl φ hφ hiso]
    have h3 := hfa hL1 hcube K Pl (N.pull φ) m hm hNφ h2
    rw [hcL φ, (cls_eq_iff Pl.7 (LB.isLB_linComb hNφ _ _)).2 h3, cls_linComb hNφ, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cls_pull hN, ← pull_comp, inv_left_comp hφ,
      Category.id_comp]
  refine ⟨_, hL, ?_, ?_, ?_, ?_⟩
  · unfold Out.Rigidified
    refine (cls_eq_zero_iff (pull_isLB hL _)).1 ?_
    rw [cls_pull hL, hcL, eSec_inv, ← add_smul, hab, one_smul]
    have := hmon
    have he : eSec A ≫ ((𝟙 A) ^ m).left = eSec A := by
      unfold eSec
      rw [← Over.comp_left, IsMonHom.one_hom]
    rw [← he, pull_comp, ← hcM', ← cls_pull hM' _ (pull_isLB hM' _)]
    unfold Out.Rigidified at hrig'
    exact (cls_eq_zero_iff (pull_isLB hM' _)).2 hrig'
  · refine sym_of_pull_inv_cls A hL (pull_inv_cls_of_fibres hsee A hA hM hamp hL hSg ?_)
    rintro p ⟨K, hK, hKa, x, Pl, φ, hker, hφ, hiso⟩
    refine ⟨K, hK, spMap x, Pl.A, inferInstance, φ, mem_range_spMap x p hker, hφ, ?_⟩
    rw [hfibc x Pl φ hφ hiso, pull_inv_cls_of_sym Pl.A Pl.7 Pl.9]
  · have hLψ : LBIso M' ((LB.LinComb N ![𝟙 A.left, (GrpObj.inv : A ⟶ A).left]
        ![(1 - (m : ℤ)) / 2, ((m : ℤ) + 1) / 2]).pull ((𝟙 A) ^ m).left) := by
      refine (cls_eq_iff hM' (pull_isLB hL _)).1 ?_
      rw [cls_pull hL, hcL, id_pow_inv A m, pull_comp, ← hcM', hsymc, ← add_smul, hab, one_smul]
    have := het
    have hr2 := relAmple_finite_pow_iso (Sp R) A A ((𝟙 A) ^ m) M' 1 one_pos hA hA hM' hfin
    have hr1 := relAmple_finite_pow_iso (Sp R) A A ((𝟙 A) ^ m) _ 1 one_pos hA hA hL hfin
    exact hr1.2.2.1 inferInstance hsurj (hr2.2.2.2 _ (pull_isLB hL _) hLψ hampM')
  · intro K _ _ x Pl φ hφ hiso
    refine (cls_eq_iff Pl.7 (pull_isLB hL φ)).1 ?_
    rw [cls_pull hL, hfibc x Pl φ hφ hiso]
end GlobalTheory.OddDescent
