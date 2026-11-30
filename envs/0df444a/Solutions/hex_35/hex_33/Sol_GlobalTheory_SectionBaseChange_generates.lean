-- Prove2me | solution 1 for GlobalTheory.SectionBaseChange.generates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:53:48.329233+00:00
-- url     : https://prove2.me/submissions/4b0febb7-f7f8-4024-b8f8-28c01a3d70a3

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Theorems.hex_11.hex_35.Thm_GlobalTheory_SectionBaseChange_fibre_nonzero_of_pull
import Theorems.hex_9d.hex_24.Thm_GlobalTheory_SectionBaseChange_gs_comp_stalkMap
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_SectionBaseChange_existsUnique_of_local
import Theorems.hex_11.hex_83.Thm_GlobalTheory_SectionBaseChange_generates_local
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_a9.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_fromSpec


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SectionBaseChange
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1
namespace GlobalTheory.SectionBaseChange
theorem _root_.solution (hS : SecBaseChangeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) {R' : Type} [CommRing R']
    {t : Sp R' ⟶ S} {X' : Scheme.{0}} {q : X' ⟶ Sp R'} {φ : X' ⟶ P.A.left} (hφ : IsPullback φ q P.A.hom t) {L' : LB X'}
    (hL' : L'.IsLB) (hw : LBIso L' (P.L.pull φ)) (θ : L'.Sec) (hθ : ∀ y : Sp R', ∃ x : X', q x = y ∧ x ∈ nonzeroLocus θ)
    (s : L'.Sec) : ∃! a : R', ∀ i, s.f i = constFn q _ a * θ.f i := by
  choose V hV H using generates_local hS P
  let Rel : ∀ U : (Sp R').Opens, Γ(Sp R', U) → Prop := fun U a => ∀ k, ∀ x ∈ L'.U k, q x ∈ U →
    gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)
  have main : ∃! a, Rel ⊤ a := by
    refine existsUnique_of_local Rel (fun U => IsAffineOpen U ∧ ∃ p, U ≤ t ⁻¹ᵁ V p) (fun x W hx => ?_)
      (fun U W h a ha k x hk hx => (ha k x hk (h hx)).trans (congrArg₂ (· * ·) (gs_res q x h hx a).symm rfl))
      (fun a h k x hk _ => ?_) ?_
    · obtain ⟨U, hU, hxU, le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ t ⁻¹ᵁ V (t x) from ⟨hx, hV _⟩)
      exact ⟨U, fun y hy => (le hy).1, hxU, hU, t x, fun y hy => (le hy).2⟩
    · obtain ⟨U, hU, h'⟩ := h (q x)
      exact (h' k x hk hU).trans (congrArg₂ (· * ·) (gs_res q x le_top hU a) rfl)
    rintro U ⟨hU, p, hp⟩
    let u : Sp Γ(Sp R', U) ⟶ Sp R' := hU.fromSpec
    have hι : IsOpenImmersion u := hU.isOpenImmersion_fromSpec
    have mι : ∀ z, u z ∈ U := fun z => hU.range_fromSpec.le ⟨z, rfl⟩
    let T : Over S := Over.mk (u ≫ t)
    have big : IsPullback (snd T P.A).left (fst T P.A).left P.A.hom (u ≫ t) := (IsPullback.of_hasPullback _ _).flip
    let ρ : (T ⊗ P.A).left ⟶ X' := hφ.lift (snd T P.A).left ((fst T P.A).left ≫ u) (by rw [Category.assoc]; exact big.w)
    have ρ₁ : ρ ≫ φ = (snd T P.A).left := hφ.lift_fst _ _ _
    have ρ₂ : ρ ≫ q = (fst T P.A).left ≫ u := hφ.lift_snd _ _ _
    have sq : IsPullback ρ (fst T P.A).left q u := IsPullback.of_right (by rw [ρ₁]; exact big) ρ₂ hφ
    have hρ : IsOpenImmersion ρ := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip hι
    have hM : (LPow P.A P.L (1 : ℕ) T).IsLB := DVR.linComb_isLB P.L P.isLB _ _
    have m : ∀ (j : Fin 1 → P.L.ι) (y : (T ⊗ P.A).left), y ∈ (LPow P.A P.L (1 : ℕ) T).U j →
        ρ y ∈ (P.L.pull φ).U (fun _ => j 0) := fun j y h =>
      mem_pull.2 ((congrArg (fun e => e y ∈ P.L.U (j 0)) ρ₁).mpr (Set.mem_iInter.1 h 0))
    let cp : ChartPull (LPow P.A P.L (1 : ℕ) T) (P.L.pull φ) ρ :=
      { idx := fun j _ => j 0
        le := m
        g := fun y i j hi hj => (gm_linComb P.L _ _ (𝟙 _) y i j hi hj).trans
          (Eq.trans (by rw [ρ₁, Fin.prod_univ_one, Nat.cast_one, zpow_one, Category.id_comp])
            (gm_pull_g P.L φ ρ y _ _ (m i y hi) (m j y hj)).symm) }
    obtain ⟨w, hw'⟩ := LBIso.chartPull cp (chartPullPull L' ρ ρ rfl) hw.symm
    have down := sec_pull_down ((isGen_iff w).1 hw') hL' hM
    obtain ⟨θU, hθU⟩ := down θ
    obtain ⟨sU, hsU⟩ := down s
    have G := H p _ (u ≫ t) (fun z => hp (mι z)) θU (fibre_nonzero_of_pull hM hθU sq hθ) sU
    have key : ∀ (a : Γ(Sp R', U)) (y : (T ⊗ P.A).left) k j, ρ y ∈ L'.U k → y ∈ (LPow P.A P.L (1 : ℕ) T).U j →
        (gs (𝟙 _) y _ (sU.f j) = cst (fst T P.A).left y a * gs (𝟙 _) y _ (θU.f j) ↔
        gs (𝟙 X') (ρ y) _ (s.f k) = gs q (ρ y) U a * gs (𝟙 X') (ρ y) _ (θ.f k)) := fun a y k j hk hj => by
      have hq : q (ρ y) ∈ U := (congrArg (fun e => e y ∈ U) ρ₂).mpr (mι _)
      have inj : Function.Injective (ρ.stalkMap y).hom := (ConcreteCategory.bijective_of_isIso (ρ.stalkMap y)).1
      have c : (ρ.stalkMap y).hom (gs q (ρ y) U a) = cst (fst T P.A).left y a := by
        rw [gs_comp_stalkMap ρ q y U hq, ρ₂]
        refine (gs_fromSpec hU le_rfl _ y a).trans (congrArg _ ?_)
        simp
      have e₁ := hsU _ (𝟙 _) y k j hk hj
      have e₂ := hθU _ (𝟙 _) y k j hk hj
      rw [Category.id_comp] at e₁ e₂
      rw [← inj.eq_iff, map_mul, c, ← gs_stalkMap ρ y _ hk, ← gs_stalkMap ρ y _ hk, e₁, e₂, mul_left_comm,
        Units.mul_right_inj]
    refine (existsUnique_congr fun a => ⟨fun h k x hk hx => ?_, fun h j y hj => ?_⟩).1 G
    · obtain ⟨z, hz⟩ : ∃ z, u z = q x := hU.range_fromSpec.ge hx
      obtain ⟨y, h₁, -⟩ := Scheme.exists_preimage_of_isPullback sq x z hz.symm
      obtain rfl : ρ y = x := h₁
      obtain ⟨j, hj⟩ := exists_chart hM y
      exact (key a y k j hk hj).1 (h j y hj)
    · obtain ⟨k, hk⟩ := exists_chart hL' (ρ y)
      exact (key a y k j hk hj).2 (h k _ hk ((congrArg (fun e => e y ∈ U) ρ₂).mpr (mι _)))
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R')).inv
  obtain ⟨r, hr, hu⟩ := main
  obtain ⟨a, rfl⟩ := bij.2 r
  exact ⟨a, (sec_eq_iff _ _ _ _).2 fun k x hk => hr k x hk trivial,
    fun a' ha' => bij.1 (hu _ fun k x hk _ => (sec_eq_iff _ _ _ _).1 ha' k x hk)⟩
end GlobalTheory.SectionBaseChange
