-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.principalPolarisation_exists_unique_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:33:36.057979+00:00
-- url     : https://prove2.me/submissions/f598a045-1ab8-4499-aa34-ae1f97e62441

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_8a.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_linComb
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_94.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_of_id
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hT : SecTwistSt) {K : Type} [Field K] (P : PolAV (Sp K)) :
    ∃ b : LB.Sec P.L, ∀ s : LB.Sec P.L, ∃! a : K, ∀ i, s.f i = constFn P.A.hom _ a * b.f i := by
  obtain ⟨⟨b, hb⟩, -⟩ := hT _ P 1 le_rfl K (𝟙 _) 1
  let T : Over (Sp K) := Over.mk (𝟙 _)
  have := P.isAb.comm
  have e : translPt P.A (1 : T ⟶ P.A) = snd T P.A := by
    show (fst T P.A ≫ 1) * snd T P.A = _
    rw [MonObj.comp_one, _root_.one_mul]
  obtain ⟨w, hw⟩ := exists_iso_linComb (F := (snd T P.A).left) P.isLB (K := Fin 2)
    ![(snd T P.A).left, (translPt P.A (1 : T ⟶ P.A)).left] ![((1 : ℕ) : ℤ) - 1, 1] (fun U _ k => by
      rw [e]; simp [Fin.prod_univ_succ])
  have hw' := (isGen_iff w).1 hw
  have hM := linComb_isLB P.L P.isLB (K := Fin 2) ![(snd T P.A).left, (translPt P.A (1 : T ⟶ P.A)).left]
    ![((1 : ℕ) : ℤ) - 1, 1]
  let ρ : P.A ⟶ T ⊗ P.A := lift (Over.homMk P.A.hom (Category.comp_id _)) (𝟙 _)
  have ρ₂ : ρ.left ≫ (snd T P.A).left = 𝟙 _ := congrArg (fun q => q.left) (lift_snd _ _ : ρ ≫ _ = _)
  have ρ₁ : ρ.left ≫ (fst T P.A).left = P.A.hom := congrArg (fun q => q.left) (lift_fst _ _ : ρ ≫ _ = _)
  have ρ₃ : (snd T P.A).left ≫ ρ.left = 𝟙 _ := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₁).trans (pullback.condition.symm.trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₂).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  have su : ∀ {M : Type} [AddCommMonoid M] (q : Fin (1 ^ P.g) → M), ∑ i, q i = q i₀ := fun q =>
    Finset.sum_eq_single i₀ (fun a _ h => absurd (Fin.ext (by have := a.2; have := i₀.2; simp at *; omega)) h) (by simp)
  have mρ : ∀ (y : P.A.left) j, y ∈ P.L.U j → (snd T P.A).left (ρ.left y) ∈ P.L.U j := fun y j h =>
    (congrArg (fun q => q y ∈ P.L.U j) ρ₂).mpr h
  obtain ⟨w', hw₂⟩ := LBIso.chartPull (chartPullSec P.L _ ρ.left ρ₂) (chartPullPull _ ρ.left ρ.left rfl) (LBIso.symm ⟨w, hw⟩)
  obtain ⟨β, hβ⟩ := sec_pull_down ((isGen_iff w').1 hw₂) hM P.isLB (b i₀)

  have basis : ∀ t : LB.Sec (twistLB P.A P.L 1 (1 : T ⟶ P.A)), ∃ a : K, ∀ k, ∀ z ∈ (twistLB P.A P.L 1 (1 : T ⟶ P.A)).U k,
      gs (𝟙 _) z _ (t.f k) = cst (fst T P.A).left z a * gs (𝟙 _) z _ ((b i₀).f k) := fun t => by
    obtain ⟨r, hr, -⟩ := hb t
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom (r i₀), fun k z hz => ?_⟩
    rw [hr k, su, gs_mul _ z _ hz, gs_res _ z _ hz, cst, Iso.hom_inv_id_apply]
    exact congrArg₂ (· * ·) ((gs_pull (𝟙 _) (fst T P.A).left z ⊤ trivial _).trans (by rw [Category.id_comp])) rfl
  have down : ∀ s : LB.Sec P.L, ∃ a : K, ∀ (y : P.A.left) j k, y ∈ P.L.U j →
      ρ.left y ∈ (twistLB P.A P.L 1 (1 : T ⟶ P.A)).U k → gs (𝟙 _) y _ (s.f j) =
        (gw w ρ.left y j k).val * (cst P.A.hom y a * gs ρ.left y _ ((b i₀).f k)) := fun s => by
    obtain ⟨t, ht⟩ := sec_pull_down hw' P.isLB hM s
    obtain ⟨a, ha⟩ := basis t
    refine ⟨a, fun y j k hj hk => ?_⟩
    have e₁ := ht _ ρ.left y j k (mρ y j hj) hk
    have e₂ := gs_of_id ρ.left y hk (ha k _ hk)
    rw [ρ₂] at e₁
    rw [ρ₁] at e₂
    exact e₁.trans (congrArg _ e₂)
  have nz : ¬ ∀ j, ∀ y ∈ P.L.U j, gs (𝟙 _) y _ (β.f j) = 0 := fun h0 => by
    have b0 : ∀ k, (b i₀).f k = 0 := fun k => fn_ext fun z hz => by
      obtain ⟨j, hj⟩ := exists_chart P.isLB ((snd T P.A).left z)
      have e₁ := hβ _ (snd T P.A).left z k j ((congrArg (fun q => q z ∈ (twistLB P.A P.L 1 (1 : T ⟶ P.A)).U k) ρ₃).mpr hz) hj
      rw [ρ₃, gs_stalkMap (snd T P.A).left z _ hj, h0 j _ hj, map_zero, mul_zero] at e₁
      rw [gs_eq _ z _ hz 0, map_zero, map_zero]; exact e₁
    obtain ⟨r, -, hu⟩ := hb (b i₀)
    have := (hu (fun _ => 0) fun k => (b0 k).trans ((su _).trans
      ((congrArg (_ * ·) (b0 k)).trans (mul_zero _))).symm).trans (hu (fun _ => 1) fun k => (b0 k).trans
      ((su _).trans ((congrArg (_ * ·) (b0 k)).trans (mul_zero _))).symm).symm
    exact zero_ne_one ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective
      ((map_zero _).trans ((congrFun this i₀).trans (map_one _).symm)))
  obtain ⟨a₀, ha₀⟩ := down β
  have h₀ : a₀ ≠ 0 := fun h => nz fun j y hy => by
    obtain ⟨k, hk⟩ := exists_chart hM (ρ.left y)
    rw [ha₀ y j k hy hk, h, cst, map_zero, gs_eq _ y ⊤ trivial, map_zero, map_zero, zero_mul, mul_zero]
  refine ⟨β, fun s => ?_⟩
  obtain ⟨a, ha⟩ := down s
  refine ⟨a * a₀⁻¹, (sec_eq_iff _ _ _ _).2 fun j y hy => ?_, fun a' ha' => ?_⟩
  · obtain ⟨k, hk⟩ := exists_chart hM (ρ.left y)
    rw [ha y j k hy hk, ha₀ y j k hy hk, mul_left_comm (cst P.A.hom y _), ← _root_.mul_assoc (cst P.A.hom y _), ← cst_mul,
      inv_mul_cancel_right₀ h₀]
  · by_contra hne
    refine nz fun j y hy => ?_
    obtain ⟨k, hk⟩ := exists_chart hM (ρ.left y)
    have e₁ := (sec_eq_iff _ _ _ _).1 ha' j y hy
    have e₂ : gs (𝟙 _) y _ (s.f j) = cst P.A.hom y (a * a₀⁻¹) * gs (𝟙 _) y _ (β.f j) := by
      rw [ha y j k hy hk, ha₀ y j k hy hk, mul_left_comm (cst P.A.hom y _), ← _root_.mul_assoc (cst P.A.hom y _), ← cst_mul,
        inv_mul_cancel_right₀ h₀]
    have e₃ : cst P.A.hom y (a' - a * a₀⁻¹) * gs (𝟙 _) y _ (β.f j) = 0 := by rw [cst_sub, sub_mul, ← e₁, e₂, sub_self]
    rw [← _root_.one_mul (gs (𝟙 _) y _ (β.f j)), ← cst_one P.A.hom y, ← inv_mul_cancel₀ (sub_ne_zero.2 hne), cst_mul,
      _root_.mul_assoc, e₃, mul_zero]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
