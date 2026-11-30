-- Prove2me | solution 1 for Auto.aux_rv_complexTwistedAverage_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:16:15.76843+00:00
-- url     : https://prove2.me/submissions/6e144220-6545-4986-95e9-05796a762512

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_9a.hex_a3.Thm_Auto_aux_rv_complex_product_expand_vec
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℂ) (x : rteRealVector n)
    (hint : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (χ s : ℂ) * ∏ i, (complexComponent ε f i (x + s • coordinateAxis i) : ℂ))) :
    complexTwistedAverage χ f x =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        (Auto.rteTwistedAverage χ (complexComponent ε f) x : ℂ) := by
  unfold complexTwistedAverage
  have hfun : (fun s : ℝ ↦ (χ s : ℂ) * ∏ i, f i (x + s • coordinateAxis i)) =
      fun s ↦ ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ((χ s : ℂ) * ∏ i, (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)) := by
    funext s
    have hprod := aux_rv_complex_product_expand_vec
      (fun i ↦ f i (x + s • coordinateAxis i))
    change (χ s : ℂ) * ∏ i, f i (x + s • coordinateAxis i) = _
    rw [hprod]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    have hcomp : ∏ i, (if ε i = 0 then
        (f i (x + s • coordinateAxis i)).re else
        (f i (x + s • coordinateAxis i)).im : ℂ) =
        ∏ i, (complexComponent ε f i (x + s • coordinateAxis i) : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hε : ε i = 0 <;> simp [complexComponent, hε]
    rw [hcomp]
    ring
  rw [hfun, integral_finsetSum Finset.univ (fun ε _ ↦ by
    change Integrable (aux_rv_complexComponentPhase ε • fun s : ℝ ↦
      (χ s : ℂ) * ∏ i, (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)) volume
    exact Integrable.smul (aux_rv_complexComponentPhase ε) (hint ε))]
  apply Finset.sum_congr rfl
  intro ε _
  rw [integral_const_mul]
  congr 1
  calc
    (∫ s : ℝ, (χ s : ℂ) * ∏ i,
        (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)) =
        ∫ s : ℝ, ((χ s * ∏ i,
          complexComponent ε f i (x + s • coordinateAxis i) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with s
      push_cast
      rfl
    _ = (∫ s : ℝ, χ s * ∏ i,
          complexComponent ε f i (x + s • coordinateAxis i) : ℝ) := by
      exact integral_ofReal
    _ = (Auto.rteTwistedAverage χ (complexComponent ε f) x : ℂ) := by
      rfl
end Auto
