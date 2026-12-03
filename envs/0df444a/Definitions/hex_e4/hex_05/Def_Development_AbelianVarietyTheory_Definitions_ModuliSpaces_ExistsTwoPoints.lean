-- Prove2me | Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
-- name    : Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:59:33.967992+00:00
-- url     : https://prove2.me/theorems/e4058178-0fcc-5bc8-a4e9-b33e4099fbd4
-- title:
--   Exists Two Points
-- statement:
--   Definitions and structural lemmas for Exists Two Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsTwoPoints.lean

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ProjSpace_mem_spOpen
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_a9.hex_f6.Thm_GlobalTheory_ProjSpace_resG_secPull_coord
import Theorems.hex_89.hex_06.Thm_GlobalTheory_ProjSpace_restrict_pullback_O1_transition
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
noncomputable section
namespace GlobalTheory.ZM.ProjCoord
variable {R : Type} [CommRing R] {N : ℕ} {A : Type} [CommRing A] {Y : Scheme.{0}}
set_option backward.isDefEq.respectTransparency false in

theorem secCoord_iff {σ : Type} (e : σ ≃ Fin (N + 1)) (φ : Y ⟶ PSpace R N) (c : R →+* A) (x : Sp A ⟶ Y)
    (hx : (x ≫ φ) ≫ PSpace.str R N = spMap c) (v : σ → A) :
    SecCoord ((O1 R N).pull φ) (fun a => Cartier.secPull (coord R N (e a)) φ) x v ↔
      ∃ hv : Ideal.span (Set.range (v ∘ e.symm)) = ⊤, x ≫ φ = pt c (v ∘ e.symm) hv := by
  have hU : ∀ j : PUnit → PUnit → Fin (N + 1), (((O1 R N).pull φ).pull x).U j = (x ≫ φ) ⁻¹ᵁ chart R N (j ⟨⟩ ⟨⟩) := fun j => by
    rw [pull_U, pull_U]; rfl
  have hval : ∀ (l : Fin (N + 1)) (j : PUnit → PUnit → Fin (N + 1)) (h : (((O1 R N).pull φ).pull x).U j ≤ x ⁻¹ᵁ ((O1 R N).pull φ).U (j PUnit.unit)),
      (x.appLE _ _ h).hom ((Cartier.secPull (coord R N l) φ).f (j PUnit.unit)) = pullRatio (x ≫ φ) _ (j ⟨⟩ ⟨⟩) (hU j).le l := fun l j h => by
    have := resG_secPull_coord φ l (j ⟨⟩) le_rfl
    rw [resG_self] at this
    rw [this, appLE_pullRatio]
  constructor
  · rintro ⟨τ, -, H⟩
    have H' : ∀ (l i : Fin (N + 1)), pullRatio (x ≫ φ) _ i (hU fun _ _ => i).le l =
        fnOn _ (v (e.symm l)) * (show Γ(Sp A, (((O1 R N).pull φ).pull x).U fun _ _ => i) from (τ.s fun _ _ => i).val) := fun l i => by
      have := (hval _ (fun _ _ => i) _).symm.trans (H (e.symm l) (fun _ _ => i) (pull_U _ _ _).le)
      rw [Equiv.apply_symm_apply] at this
      exact this
    have hle : ∀ i, (((O1 R N).pull φ).pull x).U (fun _ _ => i) ≤ spOpen (v (e.symm i)) := fun i => by
      have h1 := H' i i
      rw [pullRatio_self] at h1
      have hu : IsUnit (fnOn ((((O1 R N).pull φ).pull x).U (fun _ _ => i)) (v (e.symm i))) := IsUnit.of_mul_eq_one _ h1.symm
      have := (Sp A).basicOpen_of_isUnit hu
      rw [basicOpen_fnOn] at this
      exact inf_eq_left.1 this
    have hcov : ∀ y : Sp A, ∃ i, y ∈ (((O1 R N).pull φ).pull x).U (fun _ _ => i) := fun y => by
      obtain ⟨i, hi⟩ := exists_mem_chart R N ((x ≫ φ) y)
      exact ⟨i, (hU _).ge hi⟩
    have hv : Ideal.span (Set.range (v ∘ e.symm)) = ⊤ := by
      refine iSup_spOpen_eq_top_iff.1 (top_le_iff.1 fun y _ => ?_)
      obtain ⟨i, hi⟩ := hcov y
      exact Opens.mem_iSup.2 ⟨i, hle i hi⟩
    refine ⟨hv, hom_ext (hx.trans (pt_str c _ hv).symm) fun y => ?_⟩
    obtain ⟨i, hi⟩ := hcov y
    have h2 := (hle i).trans (pt_preimage_chart c _ hv i).ge
    refine ⟨_, hi, i, (hU _).le, h2, fun l => ?_⟩
    have h1 := H' i i
    rw [pullRatio_self] at h1
    have h3 := pullRatio_pt_mul c _ hv i l h2
    rw [H' l i]
    simp only [Function.comp] at h3
    rw [← h3, mul_assoc, ← h1, mul_one]
  · rintro ⟨hv, hp⟩
    have hle : ∀ j : PUnit → PUnit → Fin (N + 1), (((O1 R N).pull φ).pull x).U j ≤ pt c _ hv ⁻¹ᵁ chart R N (j ⟨⟩ ⟨⟩) :=
      fun j => hp ▸ (hU j).le
    have hu : ∀ j : PUnit → PUnit → Fin (N + 1), IsUnit (fnOn ((((O1 R N).pull φ).pull x).U j) (v (e.symm (j ⟨⟩ ⟨⟩)))) := fun j =>
      isUnit_of_basicOpen_eq _ (by
        rw [basicOpen_fnOn]
        exact inf_eq_left.2 ((hle j).trans (pt_preimage_chart c _ hv _).le))
    refine ⟨⟨fun j => (hu j).unit⁻¹⟩, fun i j => ?_, fun a j h => ?_⟩
    · dsimp only
      rw [map_inv, map_inv, ← div_eq_mul_inv, eq_div_iff_mul_eq', inv_mul_eq_iff_eq_mul]
      refine Units.ext ?_
      have hW : (((O1 R N).pull φ).pull x).U i ⊓ (((O1 R N).pull φ).pull x).U j ≤ (x ≫ φ) ⁻¹ᵁ chart R N (i ⟨⟩ ⟨⟩) :=
        inf_le_left.trans (hU i).le
      have hg : ((((O1 R N).pull φ).pull x).g i j).val = pullRatio (x ≫ φ) _ (i ⟨⟩ ⟨⟩) hW (j ⟨⟩ ⟨⟩) := by
        have h1 := restrict_pullback_O1_transition φ (i ⟨⟩) (j ⟨⟩) inf_le_left inf_le_right
        rw [resG_self] at h1
        rw [pull_g]
        have hW' : (((O1 R N).pull φ).pull x).U i ⊓ (((O1 R N).pull φ).pull x).U j ≤
            x ⁻¹ᵁ (((O1 R N).pull φ).U (i ⟨⟩) ⊓ ((O1 R N).pull φ).U (j ⟨⟩)) :=
          le_inf (inf_le_left.trans (pull_U _ _ _).le) (inf_le_right.trans (pull_U _ _ _).le)
        exact (congrArg (x.appLE _ _ hW').hom h1).trans (appLE_pullRatio x hW')
      rw [Units.val_mul, hg, pullRatio_of_eq hp hW (hp ▸ hW)]
      have h3 := pullRatio_pt_mul c _ hv (i ⟨⟩ ⟨⟩) (j ⟨⟩ ⟨⟩) (hp ▸ hW)
      refine Eq.trans (resG_fnOn inf_le_right _) (h3.symm.trans ((mul_comm _ _).trans ?_))
      exact congrArg (· * _) (resG_fnOn inf_le_left _).symm
    · rw [hval, pullRatio_of_eq hp _ (hle j)]
      have h3 := pullRatio_pt_mul c _ hv (j ⟨⟩ ⟨⟩) (e a) (hle j)
      simp only [Function.comp, Equiv.symm_apply_apply] at h3
      change _ = fnOn _ (v a) * ((hu j).unit⁻¹).val
      rw [← h3, mul_assoc, IsUnit.mul_val_inv, mul_one]
omit [CommRing A] in

theorem range_comp_symm {σ τ : Type} (e : σ ≃ τ) (v : σ → A) : Set.range (v ∘ e.symm) = Set.range v :=
  e.symm.surjective.range_comp v
section
variable (K : Type) [Field K] (g n N' : ℕ) {M : ℕ} (e : Ix g (N' ^ 2) ≃ Fin (M + 1))
def cosetOpen : (PSpace K M).Opens :=
  ⟨⋂ a : Ix g (N' ^ 2), ((⨆ c : Ix g (N' ^ 2), chart K M (e (a + (N' / n) • c)) : (PSpace K M).Opens) : Set (PSpace K M)),
    haveI := Finite.of_equiv _ e.symm
    isOpen_iInter_of_finite fun _ => Opens.isOpen _⟩
theorem pt_mem_cosetOpen {β : K →+* A} {v : Ix g (N' ^ 2) → A} (hv : Ideal.span (Set.range (v ∘ e.symm)) = ⊤) (q : Sp A) :
    pt β _ hv q ∈ cosetOpen K g n N' e ↔ Coset n N' v q.asIdeal := by
  refine Set.mem_iInter.trans (forall_congr' fun a => Opens.mem_iSup.trans (exists_congr fun c => ?_))
  have := pt_preimage_chart β _ hv (e (a + (N' / n) • c))
  refine Iff.trans (b := q ∈ spOpen ((v ∘ e.symm) (e (a + (N' / n) • c)))) (this ▸ Iff.rfl) ?_
  rw [mem_spOpen, Function.comp, Equiv.symm_apply_apply]
def mmBot : MMPre (o := K) (g := g) n N' ⊥ where
  MM := cosetOpen K g n N' e
  s := (cosetOpen K g n N' e).ι ≫ PSpace.str K M
  qproj := by
    have := isProper_str K M
    have : IsLocallyNoetherian (PSpace K M) := LocallyOfFiniteType.isLocallyNoetherian (PSpace.str K M)
    exact ⟨M, _, inferInstance, inferInstance, rfl⟩
  flat := inferInstance
  reduced := by
    have : ∀ i, AlgebraicGeometry.IsReduced ((chartCover K M).X i) := fun i =>
      inferInstanceAs (AlgebraicGeometry.IsReduced (Sp (MvPolynomial {j // j ≠ i} K)))
    have : AlgebraicGeometry.IsReduced (PSpace K M) := AlgebraicGeometry.IsReduced.of_openCover _ (chartCover K M)
    exact isReduced_of_isOpenImmersion (cosetOpen K g n N' e).ι
  de := (O1 K M).pull (cosetOpen K g n N' e).ι
  isLB := LB.isLB_pull (O1_isLB K M) _
  th a := Cartier.secPull (coord K M (e a)) _
  loc R _ β x v hx h := by
    obtain ⟨hv, hp⟩ := (secCoord_iff e _ β x (by simpa using hx) v).1 h
    refine ⟨fun F hF => by rw [Ideal.mem_bot.1 hF, eval₂_zero], fun q hq => ?_⟩
    refine (pt_mem_cosetOpen K g n N' e (β := β) hv ⟨q, hq⟩).1 ?_
    rw [← hp]
    exact (x ⟨q, hq⟩).2
  pts R _ β v h := by
    have hv : Ideal.span (Set.range (v ∘ e.symm)) = ⊤ := by
      rw [range_comp_symm]
      by_contra hne
      obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨c, hc⟩ := h.2 q hq.isPrime 0
      exact hc (hle (Ideal.subset_span ⟨_, rfl⟩))
    have hr : Set.range (pt β _ hv) ⊆ Set.range (cosetOpen K g n N' e).ι := by
      rintro _ ⟨q, rfl⟩
      exact ⟨⟨_, (pt_mem_cosetOpen K g n N' e hv q).2 (h.2 _ q.isPrime)⟩, rfl⟩
    have hl := IsOpenImmersion.lift_fac (cosetOpen K g n N' e).ι (pt β _ hv) hr
    have hs : IsOpenImmersion.lift (cosetOpen K g n N' e).ι (pt β _ hv) hr ≫ (cosetOpen K g n N' e).ι ≫ PSpace.str K M = spMap β := by
      rw [← Category.assoc, hl, pt_str]
    refine ⟨_, ⟨hs, (secCoord_iff e _ β _ (by simpa using hs) v).2 ⟨hv, hl⟩⟩, fun x hx => ?_⟩
    obtain ⟨_, hp⟩ := (secCoord_iff e _ β x (by simpa using hx.1) v).1 hx.2
    rw [← cancel_mono (cosetOpen K g n N' e).ι, hl, hp]
end
end GlobalTheory.ZM.ProjCoord


