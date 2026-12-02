-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_step_sigma_LM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:24.507391+00:00
-- url     : https://prove2.me/submissions/9650dbed-f7b2-43cd-8008-32b7791125a1

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_f8.hex_98.Thm_UnitaryProducts_PaperProof_all_grid_mem
public import Theorems.hex_d8.hex_cc.Thm_UnitaryProducts_PaperProof_uniform_local_bounds
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_61.hex_69.Thm_UnitaryProducts_Prose_frameOp_change_split
public import Theorems.hex_ab.hex_16.Thm_UnitaryProducts_Prose_frameOp_split_norm_bound
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖ ≤
      (frameBound w * M + 2 * frameLip w * (T / N) * L ^ 2) / N := by
  -- Taking equal eigenvalue indices in the width hypothesis gives 0 ≤ w.
  have hw₀ : 0 ≤ w := by simpa using hwidth 0 (by omega) 0 0
  intro Yb
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbd 0 ⟨le_rfl, zero_le_one⟩)
  have hB := frameBound_nonneg hw₀
  have hD := frameLip_nonneg hw₀
  have hr₁ : 0 ≤ (j : ℤ) - 1 ∧ (j : ℤ) - 1 ≤ N := by omega
  have hr₂ : 0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ N := by omega
  let a : ℝ := (((j : ℤ) - 1 : ℤ) : ℝ) / N
  let b : ℝ := ((j : ℤ) : ℝ) / N
  have ha : a ∈ Icc (0 : ℝ) 1 := all_grid_mem hr₁
  have hb : b ∈ Icc (0 : ℝ) 1 := all_grid_mem hr₂
  let hΩa := Separation.isHermitian_real_smul (hH a ha) (T / N)
  let hΩb := Separation.isHermitian_real_smul (hH b hb) (T / N)
  have hca := norm_sub_smul_one_le_of_eigenvalues hΩa hw₀ (eigen_interval hΩa (hwidth _ hr₁))
  have hcb := norm_sub_smul_one_le_of_eigenvalues hΩb hw₀ (eigen_interval hΩb (hwidth _ hr₂))
  have hf := (Prose.frameOp_change_split ((T / N) • H a) ((T / N) • H b) (Hd a) (Hd b)).trans
    (Prose.frameOp_split_norm_bound hw hca hcb)
  have hstep : |b - a| = 1 / N := by
    simp [a, b, ← sub_div, abs_of_pos hn]
  have hΩdiff := (uniform_local_bounds (N := N) hT H Hd hd hbd hl ha hb).2.1
  simp only [abs_mul, abs_of_pos hn, hstep, mul_one_div_cancel hn.ne', mul_one] at hΩdiff
  have hDdiff : ‖Hd b - Hd a‖ ≤ M / N := by
    simpa only [hstep, mul_one_div] using hl a ha b hb
  -- The auxiliary two-point series estimate separates the two input changes.
  have hbound : ‖Yb b - Yb a‖ ≤
      frameBound w * (M / N) +
        2 * frameLip w * (T / (N : ℝ) ^ 2 * L) * L := by
    apply hf.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hDdiff hB)
      (mul_le_mul (mul_le_mul_of_nonneg_left hΩdiff (by positivity)) (hbd a ha)
        (norm_nonneg _) (by positivity))
  -- Normalize the indexed endpoints, then collect the common factor 1/N.
  simp only [a, b, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hbound
  exact hbound.trans_eq (by ring)
end UnitaryProducts.PaperProof
