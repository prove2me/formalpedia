-- Prove2me | solution 1 for Auto.aux_prism_lintegral_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:36:25.788147+00:00
-- url     : https://prove2.me/submissions/924b2970-3b4b-4b0e-8c1b-1442d096bec7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_dc.hex_ef.Thm_Auto_aux_measurePreserving_prismPullback
public import Theorems.hex_eb.hex_99.Thm_Auto_aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
public import Theorems.hex_ab.hex_04.Thm_Auto_aux_prismLpExponent_factor_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (hF : F ∈ normalizedFunctionTuples n)
    (u : RealVector k) (s : ℝ) :
    ∫⁻ z : RealVector n, ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
      ‖F (prismIndex hk hkn hi.2)
        (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ ∂volume ≤ 1 := by
  let p : (Fin k → Fin 2) × Fin (n - k + 1) → ℕ := fun hi =>
    aux_prismLpExponent n k hk hkn hi.2
  let G : (Fin k → Fin 2) × Fin (n - k + 1) → RealVector n → ℝ := fun hi z =>
    F (prismIndex hk hkn hi.2) (aux_prismPullback n k hkn hi.1 hi.2 u s z)
  have hp (hi : (Fin k → Fin 2) × Fin (n - k + 1)) : p hi ≠ 0 := by
    dsimp [p, aux_prismLpExponent]
    positivity
  have hGmeas (hi : (Fin k → Fin 2) × Fin (n - k + 1)) :
      AEMeasurable (G hi) volume := by
    dsimp [G]
    exact (F (prismIndex hk hkn hi.2)).continuous.measurable.comp_aemeasurable
      (aux_measurePreserving_prismPullback n k hkn hi.1 hi.2 u s).measurable.aemeasurable
  have hsum : ∑ hi : (Fin k → Fin 2) × Fin (n - k + 1), ((p hi : ℝ)⁻¹) = 1 := by
    simpa [p] using aux_prismLpExponent_factor_sum n k hk hkn
  have hholder := aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
    volume G hGmeas p hp hsum
  have hGnorm (hi : (Fin k → Fin 2) × Fin (n - k + 1)) :
      eLpNorm (G hi) (p hi : ℝ≥0∞) volume = 1 := by
    calc
      eLpNorm (G hi) (p hi : ℝ≥0∞) volume =
          eLpNorm (F (prismIndex hk hkn hi.2)) (p hi : ℝ≥0∞) volume := by
        simpa [G, Function.comp_def] using
          (eLpNorm_comp_measurePreserving
            (g := F (prismIndex hk hkn hi.2))
            (f := aux_prismPullback n k hkn hi.1 hi.2 u s)
            (F (prismIndex hk hkn hi.2)).continuous.aestronglyMeasurable
            (aux_measurePreserving_prismPullback n k hkn hi.1 hi.2 u s))
      _ = 1 := by
        change eLpNorm (F (prismIndex hk hkn hi.2))
          ((2 ^ ((prismIndex hk hkn hi.2).1 +
            min (n - (prismIndex hk hkn hi.2).1) 2) : ℕ) : ℝ≥0∞) volume = 1
        exact hF (prismIndex hk hkn hi.2)
  calc
    (∫⁻ z : RealVector n, ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
        ‖F (prismIndex hk hkn hi.2)
          (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ ∂volume) =
        ∫⁻ z : RealVector n, ∏ hi, ‖G hi z‖ₑ ∂volume := by rfl
    _ ≤ ∏ hi, eLpNorm (G hi) (p hi : ℝ≥0∞) volume := hholder
    _ = 1 := by
      simp_rw [hGnorm]
      simp
end Auto
