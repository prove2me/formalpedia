-- Prove2me | solution 1 for Auto.aux_reduction_rho_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:34.467122+00:00
-- url     : https://prove2.me/submissions/56997900-2b59-4f22-9bd1-aa097f00039c

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (j : ℤ) :
    (∫ x : ℝ, |rhoKernel n D.a h j x|) ≤ 4 * C_rhoKernelsReduction := by
  let B : ℝ → ℝ := fun x =>
    scaledBracketBumpReal 2 (rhoLowerScale D.a h j) x +
      scaledBracketBumpReal 2 (rhoUpperScale D.a h j) x
  have hminus : 0 < rhoLowerScale D.a h j := by
    unfold rhoLowerScale
    split
    · exact (D.a_spaced _).1
    · exact mul_pos (by positivity) (D.a_spaced _).1
  have hplus : 0 < rhoUpperScale D.a h j :=
    mul_pos (by positivity) (D.a_spaced _).1
  have hrho : Integrable (rhoKernel n D.a h j) :=
    aux_memW0_integrable_of_addHaar (rhoKernelsReduction hn D.a D.a_spaced h j).1
  have hB : Integrable B := by
    dsimp [B]
    exact (aux_integrable_scaledBracketBumpReal 2 _ (by norm_num) hminus).add
      (aux_integrable_scaledBracketBumpReal 2 _ (by norm_num) hplus)
  have hCB : Integrable (fun x => C_rhoKernelsReduction * B x) := hB.const_mul _
  have hpoint (x : ℝ) : |rhoKernel n D.a h j x| ≤ C_rhoKernelsReduction * B x := by
    simpa [B] using (rhoKernelsReduction hn D.a D.a_spaced h j).2.2 x
  have hmono : (∫ x : ℝ, |rhoKernel n D.a h j x|) ≤
      ∫ x : ℝ, C_rhoKernelsReduction * B x := by
    apply integral_mono
    · simpa only [Real.norm_eq_abs] using hrho.norm
    · exact hCB
    · exact hpoint
  have hBint : (∫ x : ℝ, B x) = 4 := by
    dsimp [B]
    rw [integral_add
      (aux_integrable_scaledBracketBumpReal 2 _ (by norm_num) hminus)
      (aux_integrable_scaledBracketBumpReal 2 _ (by norm_num) hplus)]
    have hm : (∫ x : ℝ, scaledBracketBumpReal 2 (rhoLowerScale D.a h j) x) = 2 := by
      calc
        (∫ x : ℝ, scaledBracketBumpReal 2 (rhoLowerScale D.a h j) x) =
            2 / (2 - 1) := by
              simpa [aux_scaledBracketBumpReal_neg] using
                (aux_integral_scaledBracketBumpReal_eq 2 (rhoLowerScale D.a h j) 0
                  (by norm_num) hminus)
        _ = 2 := by norm_num
    have hp : (∫ x : ℝ, scaledBracketBumpReal 2 (rhoUpperScale D.a h j) x) = 2 := by
      calc
        (∫ x : ℝ, scaledBracketBumpReal 2 (rhoUpperScale D.a h j) x) =
            2 / (2 - 1) := by
              simpa [aux_scaledBracketBumpReal_neg] using
                (aux_integral_scaledBracketBumpReal_eq 2 (rhoUpperScale D.a h j) 0
                  (by norm_num) hplus)
        _ = 2 := by norm_num
    rw [hm, hp]
    norm_num
  calc
    (∫ x : ℝ, |rhoKernel n D.a h j x|) ≤
        ∫ x : ℝ, C_rhoKernelsReduction * B x := hmono
    _ = C_rhoKernelsReduction * (∫ x : ℝ, B x) := by rw [integral_const_mul]
    _ = 4 * C_rhoKernelsReduction := by rw [hBint]; ring
end Auto
