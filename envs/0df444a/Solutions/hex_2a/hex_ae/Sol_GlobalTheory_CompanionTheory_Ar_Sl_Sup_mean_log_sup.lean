-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Sup.mean_log_sup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:32:34.505501+00:00
-- url     : https://prove2.me/submissions/38e96048-b9b1-4776-aaa8-7b73fcf93663

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_70.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordWeak
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Definitions.hex_74.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNormStatement
import Definitions.hex_2c.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBoundStatement
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMean
import Theorems.hex_0e.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_Ef_le
import Theorems.hex_d1.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_Ef_nonneg
import Theorems.hex_3b.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_final_bound
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_log_one_add_le
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_add
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_const
import Theorems.hex_fb.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_eq
import Theorems.hex_6b.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_mono
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_mul
import Theorems.hex_60.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_tors_mean
import Theorems.hex_72.hex_53.Thm_GlobalTheory_T_theta_function_archimedean_frame
import Theorems.hex_03.hex_37.Thm_GlobalTheory_T_theta_function_even_bound
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_T_theta_multiplier_quadratic_character
import Theorems.hex_22.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_Sup_finrank_pos__b1f47ba76039
import Theorems.hex_fa.hex_37.Thm_P2M_GroundTheory_Heights__Heights_WeakMatrixArithmetic_intersectionNumber_baseChange_49a51a11ea52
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Sup
theorem solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type)
    [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (Φ : ℝ), 1 ≤ D.g → 0 ≤ Φ → D.HasTheta th Φ →
    ∃ M : (L →+* ℂ) → ℝ, (∀ σ, 0 < M σ) ∧ D.SupLe th M ∧
      mean L (fun σ => Real.log (M σ)) ≤ Φ + C * D.g * Real.log (2 + D.g + Φ) := by
  obtain ⟨C₀, hC₀, hN⟩ := GlobalTheory.T.theta_function_even_bound
  obtain ⟨C, hC, hW⟩ := WeakMatrixArithmetic.intersectionNumber_baseChange C₀ hC₀
  obtain ⟨C', hC', hF⟩ := final_bound C₀ C hC₀ hC
  refine ⟨C', hC', ?_⟩
  intro E _ _ _ H L _ _ D th Φ hg hΦ hth
  obtain ⟨b, hb, hmean⟩ := hth
  have hfr := GlobalTheory.T.theta_function_archimedean_frame E H L D
  have hun := GlobalTheory.T.theta_multiplier_quadratic_character E H L D
  have hdata : ∀ (σ : L →+* ℂ) (a : D.Frame σ), ∃ (θ : (Fin D.g → ℂ) → ℂ) (ρ : ℝ), a.IsFn th θ ∧ 0 < ρ ∧
      ρ ≤ √(2 * D.g) ∧ 0 < b σ ∧ (∀ w, a.nrm 1 θ w ≤ b σ * Real.exp (Ef D.g C₀ ρ)) ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin D.g → ℂ),
        (∀ i, (m : ℂ) • r i ∈ a.u.Λ ∧ θ (r i) ≠ 0) →
        (∀ w : Fin D.g → ℂ, (m : ℂ) • w ∈ a.u.Λ → θ w ≠ 0 → ∃! i, w - r i ∈ a.u.Λ) →
        Nonempty Ix ∧ (Fintype.card Ix : ℝ) * (Real.pi / 96 * (ρ ^ 2)⁻¹ - Ef D.g C₀ ρ) ≤
          ∑ i, -Real.log (a.nrm 1 θ (r i) / b σ) := by
    intro σ a
    obtain ⟨θ, hθ, -⟩ := ((hfr σ).2 a).1 1 th
    have hT := ((hfr σ).2 a).2.1 1 th θ hθ
    have hL := hb σ a θ hθ
    obtain ⟨u1, u2, u3, u4⟩ := hun σ a
    obtain ⟨ρ, h0, h1, h2, h3⟩ := hN a hg u1 u2 u3 u4 θ (b σ) hT hL
    exact ⟨θ, ρ, hθ, h0, h1, hL.1, h2, h3⟩
  choose θ ρ hfn hρ0 hρ1 hbp hsup hev using hdata
  have hfr0 : ∀ σ, Nonempty (D.Frame σ) := fun σ => (hfr σ).1
  let f₀ : ∀ σ, D.Frame σ := fun σ => (hfr0 σ).some
  have hbpos : ∀ σ, 0 < b σ := fun σ => hbp σ (f₀ σ)
  let φ : ℝ → ℝ := fun r => Real.pi / 96 * (r ^ 2)⁻¹ - Ef D.g C₀ r
  have hQ : ∀ f : ∀ σ, D.Frame σ, ∑ σ, φ (ρ σ (f σ)) ≤ ∑ σ, Real.log (b σ) := fun f =>
    tors_mean D th f (fun σ => θ σ (f σ)) (fun σ => hfn σ (f σ)) b (fun σ => φ (ρ σ (f σ))) hbpos
      (fun σ => hev σ (f σ))
  let K₁ : ℝ := 2 * (C₀ * D.g * Real.log (2 * D.g)) + 96 / Real.pi * (D.g : ℝ) ^ 2
  have hφ : ∀ r, 0 < r → Ef D.g C₀ r ≤ φ r + K₁ := fun r hr => Ef_le C₀ hr
  have hφ0 : ∀ r, 0 < r → 0 ≤ φ r + K₁ := fun r hr => (Ef_nonneg hg hC₀ hr).trans (hφ r hr)
  have hbdd : ∀ σ₀, BddAbove (Set.range fun a : D.Frame σ₀ => Ef D.g C₀ (ρ σ₀ a)) := by
    intro σ₀
    classical
    refine ⟨∑ σ, Real.log (b σ) + ∑ _σ : L →+* ℂ, K₁, ?_⟩
    rintro _ ⟨a, rfl⟩
    let f : ∀ σ, D.Frame σ := Function.update f₀ σ₀ a
    have h1 := hQ f
    have h2 : φ (ρ σ₀ (f σ₀)) + K₁ ≤ ∑ σ, (φ (ρ σ (f σ)) + K₁) :=
      Finset.single_le_sum (f := fun σ => φ (ρ σ (f σ)) + K₁) (fun σ _ => hφ0 _ (hρ0 σ (f σ))) (Finset.mem_univ σ₀)
    rw [Finset.sum_add_distrib] at h2
    have h3 : f σ₀ = a := Function.update_self ..
    rw [h3] at h2
    have h4 := hφ _ (hρ0 σ₀ a)
    simp only at h4 ⊢
    linarith
  let e : (L →+* ℂ) → ℝ := fun σ => sSup (Set.range fun a : D.Frame σ => Ef D.g C₀ (ρ σ a))
  have hle : ∀ σ (a : D.Frame σ), Ef D.g C₀ (ρ σ a) ≤ e σ := fun σ a => le_csSup (hbdd σ) ⟨a, rfl⟩
  have hnear : ∀ σ, ∃ a : D.Frame σ, e σ - 1 < Ef D.g C₀ (ρ σ a) := by
    intro σ
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (show e σ - 1 < e σ by linarith)
    exact ⟨a, h⟩
  choose f hf using hnear
  let r : (L →+* ℂ) → ℝ := fun σ => ρ σ (f σ)
  have hr0 : ∀ σ, 0 < r σ := fun σ => hρ0 σ (f σ)
  refine ⟨fun σ => b σ * Real.exp (e σ), fun σ => mul_pos (hbpos σ) (Real.exp_pos _), ?_, ?_⟩
  · intro σ a θ' hθ' w
    obtain ⟨_, -, hu⟩ := ((hfr σ).2 a).1 1 th
    have hth' : θ' = θ σ a := by
      rw [hu θ' hθ', hu _ (hfn σ a)]
    rw [hth']
    refine (hsup σ a w).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle σ a)) (hbpos σ).le
  · haveI : NeZero D.g := ⟨by omega⟩
    haveI : Nonempty (L →+* ℂ) := Fintype.card_pos_iff.1 (by
      rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
    have hm1 : finMean (fun σ => Real.pi / 96 * (r σ ^ 2)⁻¹ -
        ((D.g : ℝ) * Real.log (1 + 1 / r σ) + C₀ * D.g * Real.log (2 * D.g))) ≤ Φ := by
      rw [← mean_eq]
      refine le_trans ?_ hmean
      exact div_le_div_of_nonneg_right (hQ f) (finrank_pos' (L := L)).le
    obtain ⟨w1, -, w3⟩ := hW D.g (L →+* ℂ) r Φ (fun σ => ⟨hr0 σ, hρ1 σ (f σ)⟩) hΦ hm1
    have hnn : 0 ≤ finMean (fun σ => (r σ ^ 2)⁻¹) := by
      rw [← mean_eq]
      exact div_nonneg (Finset.sum_nonneg fun σ _ => by have := hr0 σ; positivity) (finrank_pos' (L := L)).le
    have hA : mean L (fun σ => Real.log (1 + 1 / r σ)) ≤
        Real.log 2 + 1 / 2 * Real.log (1 + C * (Φ + (D.g : ℝ) ^ 2 * Real.log (2 * D.g))) := by
      have h1 : mean L (fun σ => Real.log (1 + 1 / r σ)) ≤ mean L (fun σ => Real.log 2 + Real.posLog (1 / r σ)) :=
        mean_mono fun σ => log_one_add_le _ (by have := hr0 σ; positivity)
      rw [mean_add, mean_const, mean_eq (fun σ => Real.posLog (1 / r σ))] at h1
      have h2 : Real.log (1 + finMean (fun σ => (r σ ^ 2)⁻¹)) ≤
          Real.log (1 + C * (Φ + (D.g : ℝ) ^ 2 * Real.log (2 * D.g))) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlogM : ∀ σ, Real.log (b σ * Real.exp (e σ)) ≤ Real.log (b σ) +
        ((D.g : ℝ) * Real.log (1 + 1 / r σ) + (C₀ * D.g * Real.log (2 * D.g) + 1)) := by
      intro σ
      rw [Real.log_mul (hbpos σ).ne' (Real.exp_pos _).ne', Real.log_exp]
      have := hf σ
      simp only [Ef] at this
      change _ < (D.g : ℝ) * Real.log (1 + 1 / r σ) + _ at this
      linarith
    have hfin := mean_mono hlogM
    rw [mean_add, mean_add, mean_const, mean_mul] at hfin
    have hg0 : (0 : ℝ) ≤ D.g := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hA hg0
    have hbm : mean L (fun σ => Real.log (b σ)) ≤ Φ := hmean
    have := hF D.g Φ hg hΦ
    linarith
