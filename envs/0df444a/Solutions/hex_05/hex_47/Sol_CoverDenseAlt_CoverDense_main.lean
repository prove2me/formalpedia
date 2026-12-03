-- Prove2me | solution 1 for CoverDenseAlt.CoverDense.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:33.283184+00:00
-- url     : https://prove2.me/submissions/484a79ae-74db-4f82-a6f8-a94ec641d909

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_a0.hex_7e.Thm_CoverDenseAlt_CoverDense_exists_spec
import Theorems.hex_ae.hex_ef.Thm_CoverDenseAlt_CoverDense_lift
import Theorems.hex_c6.hex_85.Thm_CoverDenseAlt_CoverDense_aeval_aff_ne_zero
import Theorems.hex_72.hex_12.Thm_CoverDenseAlt_CoverDense_exists_form
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
namespace CoverDenseAlt.CoverDense
theorem _root_.solution {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} [∀ k, Fintype (ι₁ k)]
    [∀ k, Fintype (ι₂ k)] {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (i : Ω₂ →+* Ω₁) (y : (Σ k, ι₁ k) → Ω₁)
    (b : (Σ k, ι₂ k) → Ω₂) (c₁ : ∀ k, ι₁ k) (hc₁ : ∀ k, y ⟨k, c₁ k⟩ ≠ 0) (c₂ : ∀ k, ι₂ k)
    (hc₂ : ∀ k, b ⟨k, c₂ k⟩ ≠ 0) (hb : Birational b) {f : MRing ι₁} {a : K₁ → ℕ} (ha : IsMultiHomog f a)
    (hf : f ∉ mCoordIdeal y) :
    ∃ F : MRing ι₂, (∃ a, IsMultiHomog F a) ∧ F ∉ mCoordIdeal b ∧ ∀ (L : Type) [Field L] [NumberField L],
      ∀ w ∈ ptsOver L (mCoordIdeal b), aeval w F ≠ 0 →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L') (v : (Σ k, ι₁ k) → L'),
          joinVec v (fun p => e (w p)) ∈ ptsOver L' (mCoordIdeal (joinVec y fun p => i (b p))) ∧ aeval v f ≠ 0 := by
  have hfu := aeval_aff_ne_zero hc₁ ha hf
  obtain ⟨u, hu0, hu⟩ : ∃ u : Option (Σ k, ι₁ k) → Ω₁, u none = (aeval (aff y c₁) f)⁻¹ ∧
      (fun p => u (some p)) = aff y c₁ := ⟨fun o => o.elim (aeval (aff y c₁) f)⁻¹ (aff y c₁), rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : affRing b c₂ →+* Ω₁, ∀ x, j x = i (x : Ω₂) := ⟨i.comp (affRing b c₂).subtype, fun _ => rfl⟩
  have hinj : Function.Injective j := fun x x' h => by
    rw [hj, hj] at h
    exact Subtype.ext (i.injective h)
  obtain ⟨q, hq, H⟩ := exists_spec j hinj u
  obtain ⟨F, hF, hFP, hF'⟩ := exists_form hc₂ hb q hq
  refine ⟨F, hF, hFP, fun L _ _ w hw hwF => ?_⟩
  obtain ⟨hwc, φ, hφq, hφ⟩ := hF' L w hw hwF
  obtain ⟨L', _, _, e, v, hv⟩ := H L φ hφq
  refine ⟨L', inferInstance, inferInstance, e, fun p => v (some p), ?_⟩
  refine lift j (e.comp φ) y c₁ hc₁ (fun p => i (b p)) (fun p => e (w p)) (affEl b c₂)
    (fun k => i (b ⟨k, c₂ k⟩)) (fun k => (map_ne_zero i).mpr (hc₂ k)) (fun k => e (w ⟨k, c₂ k⟩))
    (fun p => ?_) (fun p => ?_) (fun k => ⟨c₂ k, (map_ne_zero e).mpr (hwc k)⟩) f u (fun p => congrFun hu p) ?_ v hv
  · rw [hj, ← map_mul]
    exact congrArg i (mul_div_cancel₀ _ (hc₂ p.1)).symm
  · rw [RingHom.comp_apply, hφ, ← map_mul]
    exact congrArg e (mul_div_cancel₀ _ (hwc p.1)).symm
  · rw [hu, hu0]
    exact mul_inv_cancel₀ hfu
end CoverDenseAlt.CoverDense
