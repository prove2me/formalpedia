-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_fine_steps_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:57.542003+00:00
-- url     : https://prove2.me/submissions/095aadfe-3fb9-4b8e-91eb-c9546b8ca57a

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
public import Theorems.hex_3b.hex_5c.Thm_UnitaryProducts_PaperProof_norm_sub_le_maxCellError
public import Theorems.hex_7a.hex_1b.Thm_UnitaryProducts_PaperProof_midpoint_duhamel_integral
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_bc.hex_8a.Thm_UnitaryProducts_Prose_localSteps_norm_integrable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x) (n : ℕ) (s : ℕ → ℝ)
    (hs : IsCheckpointPartition n s) :
    let M := fun j ↦ H ((s j + s (j + 1)) / 2)
    let G := fun j ↦ (levelFunctionData F).1 (M j)
    ‖midpointProductOver ((levelFunctionData F).2 H) T n s - evolution H T T‖ ≤
      T * maxCellError H G n s := by
  have hU := evolution_spec hT hH hreg
  classical
  intro M G
  apply (midpoint_duhamel_integral hT hreg hH hU F hodd n s hs).trans
  apply mul_le_mul_of_nonneg_left _ hT.le
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∫ _x in s j..s (j + 1), maxCellError H G n s :=
      Finset.sum_le_sum fun j hj ↦ intervalIntegral.integral_mono_on_of_le_Ioo
        (hs.1 (Nat.le_succ j))
        (localSteps_norm_integrable zero_lt_one hreg hs (Finset.mem_range.mp hj) _)
        intervalIntegrable_const
        (fun x hx ↦ norm_sub_le_maxCellError hreg hs G (Finset.mem_range.mp hj) hx)
    _ = maxCellError H G n s := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, ← Finset.sum_mul,
        Finset.sum_range_sub, hs.2.1, hs.2.2, sub_zero, one_mul]
end UnitaryProducts.PaperProof
