-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:11:29.951504+00:00
-- url     : https://prove2.me/submissions/a3599b41-6503-4b83-a136-1fce47be6b8f

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_a4.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52
import Theorems.hex_84.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_genVal_flag_efeff923c292
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_66.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_exists_flag_dual_ed946381b07c
import Theorems.hex_88.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chartMonoZ_homog_94b18e153b90
import Theorems.hex_5e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_express_forms_e96e5190c062
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
theorem _root_.solution (y : (Σ k, ι k) → Ω) (B' : ChartBundle O (segreVec y) N E)
    (w w' e : Module.Basis (Fin N) Ω E) (x' : Fin N → K → ℤ) (hfl' : IsFlagFrame y B' w' x')
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (a₀' : K → ℤ)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (hφ' : IsTwistedDualGens y B' a₀' φ')
    (t : Fin N → Φ) (k : ℕ) (hk : k < N) (c : ∀ k, ι k) :
    ∃ bH : K → ℕ, segreVec y c ≠ 0 → ∀ β : K → ℕ, (∀ j, bH j ≤ β j) →
      ∃ s : MRing (bundleIdx (bundleIdx ι M) M') O,
        _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog s (Pi.single none 1 + vdeg (fun j => (β j + (x' ⟨k, hk⟩ j - a₀' j)).toNat)) ∧
        aeval (flagClosurePt y w e φ φ' t (k + 1)) s =
          flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ *
            aeval (flagClosurePt y w e φ φ' t (k + 1)) (chartMonoZ O M M' c β) := by
  by_cases hc : segreVec y c = 0
  · exact ⟨0, fun h => absurd hc h⟩
  have hY : ∀ j, y ⟨j, c j⟩ ≠ 0 := fun j => (Finset.prod_ne_zero_iff.1 hc) j (Finset.mem_univ _)
  obtain ⟨ψ, hψint, hψlow, hψk⟩ := exists_flag_dual y B' w' x' hfl' c hc ⟨k, hk⟩
  obtain ⟨u, hu, hψ⟩ := hφ'.generate c hc ψ hψint
  have hp := chartPow_ne_zero hY (x' ⟨k, hk⟩)
  have hexpr : algebraMap O Ω 1 ^ 0 • (chartPow y c (x' ⟨k, hk⟩) • ψ) =
      ∑ l, (u l * ∏ j, y ⟨j, c j⟩ ^ (x' ⟨k, hk⟩ j - a₀' j)) • φ' l := by
    rw [pow_zero, one_smul, hψ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    have hsplit : ∏ j, y ⟨j, c j⟩ ^ (x' ⟨k, hk⟩ j - a₀' j) =
        chartPow y c (x' ⟨k, hk⟩) * ∏ j, y ⟨j, c j⟩ ^ (-a₀' j) := by
      unfold chartPow
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg, zpow_add₀ (hY j)]
    rw [hsplit]
    ring
  obtain ⟨bG, bH, G, hG, hdeg, hval⟩ := express_forms (M := M) (M' := M') y w φ φ'
    (flagCoord w e t (k + 1)) c hc (1 : O) φ' (chartPow y c (x' ⟨k, hk⟩) • ψ) a₀' (x' ⟨k, hk⟩) 0 u hu hexpr
  have hgen : genVal w (flagCoord w e t (k + 1)) (chartPow y c (x' ⟨k, hk⟩) • ψ) =
      flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ := by
    refine genVal_flag w w' e hsame t k hk _ (fun j hj => ?_) ?_
    · rw [LinearMap.smul_apply, hψlow j hj, smul_zero]
    · rw [LinearMap.smul_apply, hψk, smul_eq_mul, mul_inv_cancel₀ hp]
  rw [hgen] at hval
  simp only [pow_zero, map_one, one_mul] at hval
  refine ⟨bH, fun _ β hβ => ⟨(∑ l, X ⟨none, l⟩ * G l) * chartMonoZ O M M' c (β - bH), ?_, ?_⟩⟩
  · have h1 : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (∑ l, X ⟨none, l⟩ * G l : MRing (bundleIdx (bundleIdx ι M) M') O)
        (Pi.single none 1 + vdeg bG) :=
      IsWeightedHomogeneous.sum _ _ _ fun l _ =>
        IsWeightedHomogeneous.mul (isWeightedHomogeneous_X O _ _) (hG l)
    have h2 := IsWeightedHomogeneous.mul h1 (chartMonoZ_homog (O := O) (M := M) (M' := M') c (β - bH))
    have hd : (Pi.single none 1 + vdeg (fun j => (β j + (x' ⟨k, hk⟩ j - a₀' j)).toNat) :
        Option (Option K) → ℕ) = Pi.single none 1 + vdeg bG + vdeg (β - bH) := by
      funext o
      rcases o with _ | _ | j
      · simp [vdeg]
      · simp [vdeg]
      · have h3 := hdeg j
        have h4 := hβ j
        simp [vdeg, Pi.single_apply]
        omega
    rw [hd]
    exact h2
  · have hpt : flagClosurePt y w e φ φ' t (k + 1) = pairProjCoord y w φ φ' (flagCoord w e t (k + 1)) := rfl
    have hm : chartMonoZ O M M' c β = chartMonoZ O M M' c bH * chartMonoZ O M M' c (β - bH) := by
      unfold chartMonoZ
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_add]
      congr 1
      have := hβ j
      simp only [Pi.sub_apply]
      omega
    have hs : aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1)))
        (∑ l, X ⟨none, l⟩ * G l : MRing (bundleIdx (bundleIdx ι M) M') O) =
        ∑ l, aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (G l) *
          genVal w (flagCoord w e t (k + 1)) (φ' l) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, aeval_X, mul_comm]; rfl
    rw [hpt, map_mul, hs, ← hval, hm, map_mul]
    ring
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
