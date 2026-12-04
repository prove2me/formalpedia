-- Prove2me | Definitions.hex_38.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtLevi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:51:38.905385+00:00
-- url     : https://prove2.me/theorems/3812f93b-6d8e-50b7-90d5-c4a6217c77fe
-- title:
--   Continuous At Levi
-- statement:
--   Definitions and structural lemmas for Continuous At Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtLevi.lean

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_27.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingOfFlatOfFormallyUnramified
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Theorems.hex_9b.hex_52.Thm_GlobalTheory_AlgChart_exists_of_etale
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_3f.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_leviV_congr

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts
namespace GlobalTheory.SemiPosBir
variable {k : Type} [CommRing k] {X Z : Scheme.{0}} {p : X ⟶ Sp k} {q : Z ⟶ Sp k} {σ : k →+* ℂ}
  {D : ℕ}
variable (D) in

def PosOn (f : CxPts p σ → ℝ) (S : Set (CxPts p σ)) : Prop :=
  ∀ c : AlgChart p σ D, ∀ y ∈ c.e.source ∩ S, ∀ ξ : Fin D → ℂ,
    0 ≤ (leviV D (fun v => (f (c.e.symm v) : ℂ)) (c.e y) ξ).re
theorem levi_pull {j : Z ⟶ X} (hj : j ≫ p = q) (f : CxPts p σ → ℝ) (c : AlgChart p σ D)
    (c' : AlgChart q σ D) (e : c'.U ≤ j ⁻¹ᵁ c.U) (hx : ∀ a, c'.x a = (j.appLE _ _ e).hom (c.x a))
    {z : CxPts q σ} (hz : z ∈ c'.e.source) (hz' : PtsOver.map j hj _ z ∈ c.e.source)
    (ξ : Fin D → ℂ) :
    leviV D (fun v => (f (PtsOver.map j hj _ (c'.e.symm v)) : ℂ)) (c'.e z) ξ =
      leviV D (fun v => (f (c.e.symm v) : ℂ)) (c.e (PtsOver.map j hj _ z)) ξ := by
  have he (w) (hw : w ∈ c'.e.source) (hw' : PtsOver.map j hj (spMap σ) w ∈ c.e.source) :
      c'.e w = c.e (PtsOver.map j hj (spMap σ) w) := by
    ext a
    rw [c'.apply_eq w hw, c.apply_eq _ hw', hx]
    exact valR_appLE w.1 j e (c'.source_subset hw) _
  have hS : IsOpen (c'.e.source ∩ PtsOver.map j hj (spMap σ) ⁻¹' c.e.source) :=
    c'.e.open_source.inter (c.e.open_source.preimage (PtsOver.continuous_map j hj _))
  rw [← he z hz hz']
  refine ReciprocityTheory.L2DbarEstimates.leviV_congr ?_ ξ
  filter_upwards [(isOpen_over c'.e hS).mem_nhds (mem_over c'.e hz (S := _) ⟨hz, hz'⟩)] with v hv
  have e₁ : c.e.symm v = PtsOver.map j hj _ (c'.e.symm v) := by
    have := he _ hv.2.1 hv.2.2
    rw [c'.e.right_inv hv.1] at this
    exact (congrArg c.e.symm this).trans (c.e.left_inv hv.2.2)
  rw [e₁]
theorem appLE_comp_eval {j : Z ⟶ X} (hj : j ≫ p = q) {U : X.Opens} {W : Z.Opens}
    (e : W ≤ j ⁻¹ᵁ U) (x : Fin D → Γ(X, U)) :
    (j.appLE U W e).hom.comp (MvPolynomial.eval₂Hom (algX p U) x) =
      MvPolynomial.eval₂Hom (algX q W) fun a => (j.appLE U W e).hom (x a) := by
  subst hj
  refine MvPolynomial.ringHom_ext (fun t => ?_) fun i => ?_
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    exact congrArg (fun g : Γ(Sp k, ⊤) ⟶ Γ(Z, W) => g.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t))
      (Scheme.Hom.appLE_comp_appLE j p ⊤ U W le_top e)
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
theorem PosOn.pull (j : Z ⟶ X) [IsOpenImmersion j] (hj : j ≫ p = q) {f : CxPts p σ → ℝ}
    {S : Set (CxPts p σ)} (h : PosOn D f S) :
    PosOn D (fun w => f (PtsOver.map j hj _ w)) (PtsOver.map j hj (spMap σ) ⁻¹' S) :=
  fun c' z hz ξ => by
  have e : c'.U ≤ j ⁻¹ᵁ j ''ᵁ c'.U := (j.preimage_image_eq _).ge
  have hi : IsIso (j.appLE _ _ e) := by
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  have hb := ConcreteCategory.bijective_of_isIso (j.appLE _ _ e)
  choose x hx using fun a => hb.2 (c'.x a)
  have h₁ := appLE_comp_eval hj e x
  have h₂ : (MvPolynomial.eval₂Hom (algX p (j ''ᵁ c'.U)) x).Etale := by
    refine (RingHom.Etale.respectsIso.cancel_right_isIso (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (algX p (j ''ᵁ c'.U)) x)) (j.appLE _ _ e)).1 ?_
    change ((j.appLE _ _ e).hom.comp (MvPolynomial.eval₂Hom (algX p (j ''ᵁ c'.U)) x)).Etale
    rw [h₁, show (fun a => (j.appLE _ _ e).hom (x a)) = c'.x from funext hx]
    exact c'.etale
  obtain ⟨c, hc, hU, hcx⟩ := AlgChart.exists_of_etale (y := PtsOver.map j hj (spMap σ) z)
    (c'.affine.image_of_isOpenImmersion j) x h₂
    (mem_ptsIn.2 ⟨_, mem_ptsIn.1 (c'.source_subset hz.1), rfl⟩)
  have key : ∀ (U : X.Opens) (hU : c.U = U) (e : c'.U ≤ j ⁻¹ᵁ U) (x : Fin D → Γ(X, U)),
      c.x = hU ▸ x → (∀ a, (j.appLE _ _ e).hom (x a) = c'.x a) →
      ∃ e : c'.U ≤ j ⁻¹ᵁ c.U, ∀ a, c'.x a = (j.appLE _ _ e).hom (c.x a) := by
    rintro _ rfl e x h₁ h₂
    exact ⟨e, fun a => by rw [h₁]; exact (h₂ a).symm⟩
  obtain ⟨e', hx'⟩ := key _ hU e x hcx hx
  rw [levi_pull hj f c c' e' hx' hz.1 hc]
  exact h c _ ⟨hc, hz.2⟩ ξ
end GlobalTheory.SemiPosBir


