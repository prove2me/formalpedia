-- Prove2me | solution 1 for GlobalTheory.HomFixUniv.formsOK_iff_exists_proport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:54.129642+00:00
-- url     : https://prove2.me/submissions/43b586f9-4a7d-4f89-824f-49076dd7fe9d

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacks
import Theorems.hex_24.hex_78.Thm_P2M_GlobalTheory_HomFixUniv_MapIff_eval__mul_of_isHomogeneous__b5a3d4896c25
import Theorems.hex_a5.hex_ec.Thm_GlobalTheory_HomFixUniv_MapIff_gs_eval_cst
import Theorems.hex_39.hex_0c.Thm_GlobalTheory_HomFixUniv_MapIff_exists_combSec
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f8.hex_b2.Thm_GlobalTheory_AmpleSpan_embedsBy_spec_iff
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a2.hex_60.Thm_GlobalTheory_exists_hom_of_veryAmpleBy
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv
open MapIff
namespace GlobalTheory.HomFixUniv
theorem _root_.solution : ∀ (Rg : Type) [CommRing Rg] (A₀ B₀ X T : Scheme.{0}) (f : A₀ ⟶ Sp Rg)
    (fB : B₀ ⟶ Sp Rg) (N : LB A₀) (H : LB B₀) (mA mB : ℕ) (a : Fin mA → LB.Sec N) (b : Fin mB → LB.Sec H)
    (φ : X ⟶ A₀) (p : X ⟶ T) (t : T ⟶ Sp Rg) (c : Fin mA → Fin mB → Γ(T, ⊤)),
    GlobalTheory.AmpleSpan.EmbedsBy fB b → H.IsLB → N.IsLB → φ ≫ f = p ≫ t → GlobalTheory.HomFixUniv.Generates a φ p c →
    (GlobalTheory.HomFixUniv.FormsOK a fB b φ p t c ↔
      ∃ Ψ : X ⟶ B₀, Ψ ≫ fB = p ≫ t ∧ GlobalTheory.HomFixUniv.Proport a b φ p Ψ c) := by
  intro Rg _ A₀ B₀ X T f fB N H mA mB a b φ p t c hE hH hN _ hG
  constructor
  · intro hF
    cases mB with
    | zero =>
      have : IsEmpty X := ⟨fun z => by
        obtain ⟨q, hq⟩ := exists_chart hN (φ z)
        obtain ⟨j, -⟩ := hG z q hq
        exact j.elim0⟩
      exact ⟨isInitialOfIsEmpty.to B₀, isInitialOfIsEmpty.hom_ext _ _, fun z => (IsEmpty.false z).elim⟩
    | succ n =>
      obtain ⟨s, hs⟩ := exists_combSec (mB := n + 1) hN a φ p c
      have hva : GlobalTheory.AbLaw.VeryAmpleBy fB H b := (GlobalTheory.AmpleSpan.embedsBy_spec_iff fB b).1 hE
      have hcov : ⨆ j, nonzeroLocus (s j) = ⊤ := by
        refine eq_top_iff.2 fun z _ => ?_
        obtain ⟨q, hq⟩ := exists_chart hN (φ z)
        obtain ⟨j, hj⟩ := hG z q hq
        have hk : (𝟙 X : X ⟶ X) z ∈ (N.pull φ).U (fun _ => q) := mem_pull.2 hq
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, (GlobalTheory.AmpleSpan.mem_nonzeroLocus_iff_gs (s j) (𝟙 X) z hk).2
          (by rw [hs j z q hq]; exact hj)⟩
      have hforms : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) Rg), F.IsHomogeneous d →
          (∀ k : H.ι, MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst fB (H.U k)) (fun j => (b j).f k) F = 0) →
          ∀ k : (N.pull φ).ι,
            MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst (p ≫ t) ((N.pull φ).U k)) (fun j => (s j).f k) F = 0 := by
        intro d F hFd hK k
        obtain ⟨q, rfl⟩ : ∃ q, k = fun _ => q := ⟨k PUnit.unit, rfl⟩
        refine fn_ext fun z hz => ?_
        have hq : φ z ∈ N.U q := mem_pull.1 hz
        have e : (fun j => gs (𝟙 X) z ((N.pull φ).U (fun _ => q)) ((s j).f (fun _ => q))) = comb a φ p c z q :=
          funext fun j => hs j z q hq
        rw [gs_eval_cst (p ≫ t) (𝟙 X) z _ hz, Category.id_comp, e, gs_eq (𝟙 X) z _ hz 0, map_zero, map_zero]
        exact hF d F hFd hK z q hq
      obtain ⟨Ψ, w, hΨ, -, hrel⟩ := GlobalTheory.exists_hom_of_veryAmpleBy Rg B₀ fB H n b hH hva X (p ≫ t) (N.pull φ) s
        (LB.isLB_linComb hN _ _) hcov hforms
      refine ⟨Ψ, hΨ, fun z q k hq hk j j' => ?_⟩
      have hz : z ∈ (N.pull φ).U (fun _ => q) := mem_pull.2 hq
      rw [hrel j z k (fun _ => q) hk hz, hrel j' z k (fun _ => q) hk hz, hs j z q hq, hs j' z q hq]
      ring
  · rintro ⟨Ψ, hΨ, hP⟩ d F hFd hK z q hq
    obtain ⟨j₀, hj₀⟩ := hG z q hq
    obtain ⟨j', hj'⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show Ψ z ∈ ⨆ j, nonzeroLocus (b j) by rw [hE.1]; trivial)
    obtain ⟨k, hk⟩ := GlobalTheory.AmpleSpan.exists_chart_of_mem (b j') hj'
    have hu' : IsUnit (gs Ψ z _ ((b j').f k)) := (GlobalTheory.AmpleSpan.mem_nonzeroLocus_iff_gs (b j') Ψ z hk).1 hj'
    have hPr := hP z q k hq hk
    have hB0 : IsUnit (gs Ψ z (H.U k) ((b j₀).f k)) := by
      have hu : IsUnit (gs Ψ z (H.U k) ((b j₀).f k) * comb a φ p c z q j') := hPr j' j₀ ▸ hu'.mul hj₀
      exact isUnit_of_mul_isUnit_left hu
    obtain ⟨u, hu⟩ := hj₀
    have hBC : ∀ j, gs Ψ z (H.U k) ((b j).f k) =
        (gs Ψ z (H.U k) ((b j₀).f k) * ↑u⁻¹) * comb a φ p c z q j := fun j => by
      have h1 := hPr j j₀
      rw [← hu] at h1
      calc gs Ψ z (H.U k) ((b j).f k) = gs Ψ z (H.U k) ((b j).f k) * ↑u * ↑u⁻¹ := by simp
        _ = gs Ψ z (H.U k) ((b j₀).f k) * comb a φ p c z q j * ↑u⁻¹ := by rw [h1]
        _ = _ := by ring
    have hK' := congrArg (gs Ψ z (H.U k)) (hK k)
    rw [gs_eval_cst fB Ψ z _ hk, hΨ, gs_eq Ψ z _ hk 0, map_zero, map_zero, funext hBC,
      MvPolynomial.coe_eval₂Hom, eval₂_mul_of_isHomogeneous' _ _ _ hFd] at hK'
    have hl : IsUnit ((gs Ψ z (H.U k) ((b j₀).f k) * ↑u⁻¹) ^ d) := (hB0.mul u⁻¹.isUnit).pow d
    rw [MvPolynomial.coe_eval₂Hom]
    exact hl.mul_right_eq_zero.1 hK'
end GlobalTheory.HomFixUniv
