-- Prove2me | solution 1 for GlobalTheory.ThetaGLSub.SumProper.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:57.825812+00:00
-- url     : https://prove2.me/submissions/484a0dae-bed8-4e3a-8aee-67283aae313e

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_6a.hex_d8.Thm_GlobalTheory_T_theta_submodule_chain_bounded
import Theorems.hex_9b.hex_ff.Thm_GlobalTheory_ThetaGLSub_SumProper_exists_max
import Theorems.hex_d1.hex_21.Thm_GlobalTheory_ThetaGLSub_SumProper_isIrreducible_rhoQ
import Theorems.hex_00.hex_90.Thm_GlobalTheory_ThetaGLSub_SumProper_isSmooth_rhoQ
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_ThetaGLSub_SumProper_mk_om
import Theorems.hex_c6.hex_b6.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_eq_zero_iff
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_equivariant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
theorem solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.Published.MinguezThetaGL → ∀ (k : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n m : ℕ), 1 ≤ n → 1 ≤ m →
    ∀ χ : GL (Fin n) k →* ℂˣ, IsOpen {g | χ g = 1} →
    ∀ N N' : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ), GlobalTheory.ThetaGLSub.IsSub χ N → GlobalTheory.ThetaGLSub.IsSub χ N' →
      N ≠ GlobalTheory.SplitWeil.SB _ → N' ≠ GlobalTheory.SplitWeil.SB _ → N ⊔ N' ≠ GlobalTheory.SplitWeil.SB _ := by
  intro hP hMin k _ _ _ _ n m hn hm χ hχ N N' hN hN' hne hne' hsup
  obtain ⟨L, hL⟩ := GlobalTheory.T.theta_submodule_chain_bounded hP k n m χ hχ
  obtain ⟨M, hM, hMne, hNM, hMmax⟩ := exists_max hL hN hne
  obtain ⟨M', hM', hM'ne, hNM', hM'max⟩ := exists_max hL hN' hne'
  have hout : ∀ {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)}, IsSub χ M → M ≠ SB _ →
      ∃ Φ : SB (Matrix (Fin n) (Fin m) k), (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∉ M := by
    intro M hM hMne
    by_contra H
    push_neg at H
    exact hMne (le_antisymm hM.2.1 fun φ hφ => H ⟨φ, hφ⟩)
  have hsm : IsSmooth (ofChar χ) := (isSmooth_ofChar_iff χ).2 hχ
  obtain ⟨Φ₀, hΦ₀⟩ := hout hM hMne
  obtain ⟨Φ₁, hΦ₁⟩ := hout hM' hM'ne
  have hx : (res M).mkQ Φ₀ ≠ 0 := fun h => hΦ₀ ((Submodule.Quotient.mk_eq_zero (res M)).1 h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  have hyp : ∃ f : SB (Matrix (Fin n) (Fin m) k) →ₗ[ℂ] ℂ, f ≠ 0 ∧
      ∀ (h : GL (Fin n) k) (Φ Φ' : SB (Matrix (Fin n) (Fin m) k)),
        (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 (1 : GL (Fin m) k) h Φ → f Φ' = ofChar χ h (f Φ) := by
    refine ⟨ℓ ∘ₗ (res M).mkQ, fun h0 => hℓ (LinearMap.congr_fun h0 Φ₀), fun h Φ Φ' hΦ => ?_⟩
    simp only [LinearMap.comp_apply, ofChar_apply]
    rw [mk_om hM 1 h Φ Φ' hΦ, map_one, Module.End.one_apply, map_smul, smul_eq_mul]
  obtain ⟨V₀, _, _, π', -, -, -, hU, hprop⟩ := hMin k n m hn hm ℂ (ofChar χ) hsm (isIrreducible_ofChar χ) hyp
  have omq : ∀ {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M), M ≠ SB _ →
      OmQuot 1 (rhoQ M hM.2.2) (ofChar χ) := by
    intro M hM hMne
    obtain ⟨Φ, hΦ⟩ := hout hM hMne
    refine ⟨tmap M LinearMap.id, fun h0 => hΦ ((tmap_eq_zero_iff M LinearMap.id Function.injective_id Φ).1
      (LinearMap.congr_fun h0 Φ)), tmap_equivariant hM (rhoQ M hM.2.2) LinearMap.id (fun _ _ => rfl)⟩
  obtain ⟨e⟩ := hU _ (rhoQ M hM.2.2) (isSmooth_rhoQ M hM.2.2) (isIrreducible_rhoQ hM hMne hMmax) (omq hM hMne)
  obtain ⟨e'⟩ := hU _ (rhoQ M' hM'.2.2) (isSmooth_rhoQ M' hM'.2.2) (isIrreducible_rhoQ hM' hM'ne hM'max)
    (omq hM' hM'ne)
  let F := tmap M e.toIntertwiningMap.toLinearMap
  let F' := tmap M' e'.toIntertwiningMap.toLinearMap
  have hF0 : ∀ Φ, F Φ = 0 ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M :=
    tmap_eq_zero_iff M _ (fun a b h => e.toLinearEquiv.injective h)
  have hF0' : ∀ Φ, F' Φ = 0 ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M' :=
    tmap_eq_zero_iff M' _ (fun a b h => e'.toLinearEquiv.injective h)
  have hFe := tmap_equivariant hM π' e.toIntertwiningMap.toLinearMap
    (fun g x => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x)
  have hFe' := tmap_equivariant hM' π' e'.toIntertwiningMap.toLinearMap
    (fun g x => LinearMap.congr_fun (e'.toIntertwiningMap.isIntertwining' g) x)
  have hFne : F ≠ 0 := fun h0 => hΦ₀ ((hF0 Φ₀).1 (LinearMap.congr_fun h0 Φ₀))
  obtain ⟨c, hc⟩ := hprop F F' (by rintro X (rfl | rfl); exacts [hFe, hFe']) hFne
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hΦ₁ ((hF0' Φ₁).1 (LinearMap.congr_fun hc Φ₁))
  have hker : ∀ Φ : SB (Matrix (Fin n) (Fin m) k),
      (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M' := by
    intro Φ
    rw [← hF0, ← hF0', hc, LinearMap.smul_apply, smul_eq_zero, or_iff_right hc0]
  have hMM' : M' ≤ M := fun φ hφ => (hker ⟨φ, hM'.2.1 hφ⟩).2 hφ
  apply hMne
  refine le_antisymm hM.2.1 ?_
  rw [← hsup]
  exact sup_le hNM (hNM'.trans hMM')
