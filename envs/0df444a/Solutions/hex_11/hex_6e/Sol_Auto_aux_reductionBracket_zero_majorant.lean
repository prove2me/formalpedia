-- Prove2me | solution 1 for Auto.aux_reductionBracket_zero_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:29.561074+00:00
-- url     : https://prove2.me/submissions/321e131e-82fd-4ab0-9002-8ba689cb0569

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_9e.hex_ca.Thm_Auto_aux_reductionBracketTerm_nonneg
public import Theorems.hex_48.hex_7e.Thm_Auto_aux_reduction_hzero_sum_integrable
public import Theorems.hex_c9.hex_cb.Thm_Auto_aux_reduction_hzero_sum_integral_slots
public import Theorems.hex_d4.hex_fb.Thm_Auto_aux_reduction_hzero_Crho_nonneg
public import Theorems.hex_eb.hex_51.Thm_Auto_aux_reduction_hzero_pointwise
public import Theorems.hex_a2.hex_ab.Thm_Auto_aux_reduction_hzero_coordinate_change

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D 0 j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(0 : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j v := by
  let w0 : ℝ := (v.1 + v.2) / 2
  let w1 : ℝ := (v.2 - v.1) / 2
  have hv : v = (w0 - w1, w0 + w1) := by
    rcases v with ⟨v0, v1⟩
    ext <;> dsimp [w0, w1] <;> ring
  rw [hv, aux_reduction_hzero_coordinate_change D j w0 w1]
  let F : ℝ → ℝ := fun p => ∑ q ∈ D.triples,
    aux_reduction_hzero_integrand D q j w0 w1 p
  let T : ℝ := ∑ q ∈ D.triples, ∑ slot : Fin 8,
    aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1)
  have hFint : Integrable F := by
    dsimp [F]
    exact aux_reduction_hzero_sum_integrable D j w0 w1
  have hC : 0 ≤ C_rhoKernelsReduction := aux_reduction_hzero_Crho_nonneg
  have hpoint (p : ℝ) :
      |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
        C_rhoKernelsReduction * F p := by
    dsimp [F]
    exact aux_reduction_hzero_pointwise hn D j w0 w1 p
  have hmono : (∫ p : ℝ,
      |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)|) ≤
      ∫ p : ℝ, C_rhoKernelsReduction * F p := by
    exact integral_mono_of_nonneg
      (ae_of_all _ (fun p => abs_nonneg _))
      (hFint.const_mul C_rhoKernelsReduction) (ae_of_all _ hpoint)
  have hslots : (∫ p : ℝ, F p) ≤ (2 : ℝ) ^ (9 : ℕ) * T := by
    dsimp [F, T]
    exact aux_reduction_hzero_sum_integral_slots D j w0 w1
  have hTnon : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro q hq
    apply Finset.sum_nonneg
    intro slot hslot
    exact aux_reductionBracketTerm_nonneg D 0 (q, slot) j (w0 - w1, w0 + w1)
  have hscaled : C_rhoKernelsReduction * ((2 : ℝ) ^ (9 : ℕ) * T) ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(0 : ℝ) / 3) * T := by
    have hrpow : Real.rpow 2 (-(0 : ℝ) / 3) = 1 := by norm_num
    rw [C_increaseDataBracketDomination, hrpow]
    calc
      C_rhoKernelsReduction * ((2 : ℝ) ^ (9 : ℕ) * T) =
          (C_rhoKernelsReduction * (2 : ℝ) ^ (9 : ℕ)) * T := by ring
      _ ≤ ((2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction) * T := by
        exact mul_le_mul_of_nonneg_right (by
          calc
            C_rhoKernelsReduction * (2 : ℝ) ^ (9 : ℕ) ≤
                C_rhoKernelsReduction * (2 : ℝ) ^ (10 : ℕ) :=
              mul_le_mul_of_nonneg_left (by norm_num) hC
            _ = (2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction := by ring) hTnon
      _ = ((2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction) * 1 * T := by ring
  calc
    |∫ p : ℝ, rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
        ∫ p : ℝ,
          |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ p : ℝ, C_rhoKernelsReduction * F p := hmono
    _ = C_rhoKernelsReduction * (∫ p : ℝ, F p) := by rw [integral_const_mul]
    _ ≤ C_rhoKernelsReduction * ((2 : ℝ) ^ (9 : ℕ) * T) :=
      mul_le_mul_of_nonneg_left hslots hC
    _ ≤ C_increaseDataBracketDomination * Real.rpow 2 (-(0 : ℝ) / 3) * T := hscaled
    _ = C_increaseDataBracketDomination * Real.rpow 2 (-(0 : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by rfl
end Auto
