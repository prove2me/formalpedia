-- Prove2me | solution 1 for UnitaryProducts.PaperProof.oscillation_inverse_time_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:10.01258+00:00
-- url     : https://prove2.me/submissions/47f118e1-2ae9-48b4-b86b-77dc67438578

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
public import Theorems.hex_7a.hex_6d.Thm_UnitaryProducts_PaperProof_fine_bits_oscillation
public import Theorems.hex_ba.hex_4c.Thm_UnitaryProducts_PaperProof_rem_oscillation_count_lipschitz
public import Theorems.hex_49.hex_d0.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_count_rounding
public import Theorems.hex_d9.hex_ac.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_budget
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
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
theorem _root_.solution {H U : ℝ → 𝕄}
   {T c L : ℝ}
   (hT : 0 < T)
   (hc : 0 < c)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
   (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖H x - H y‖ ≤ L * |x - y|)
    (k σ : ℕ)
   (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x)))
    (hk : Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ c / T ^ 2) :
    let n := max 1 ⌈L * T ^ 2 / (2 * c)⌉₊
    let s := fun j : ℕ ↦ (j : ℝ) / n
    IsCheckpointPartition n s ∧ (n : ℝ) ≤ 1 + L * T ^ 2 / (2 * c) ∧
      ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤ 2 * c / T := by
  -- At x = 1 and y = 0, the Lipschitz hypothesis bounds a nonnegative norm by L.
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hLip 1 (by norm_num) 0 (by norm_num))
  have hreg := UnitaryProducts.Prose.regulated_of_continuousOn
    (continuousOn_of_norm_sub_le (fun s hs t ht ↦ hLip t ht s hs))
  intro n s
  have hn := oscillation_inverse_time_count_rounding hT hc hL
  have hε : 0 < c / T ^ 2 := div_pos hc (sq_pos_of_pos hT)
  have hs := rem_oscillation_count_lipschitz hε hLip n hn.1
  refine ⟨hs.1, hn.2, ?_⟩
  have hb := fine_bits_oscillation hT hreg hH hU n s hs.1 hε.le
    (fun j hj x hx ↦ (hs.2.1 j hj x hx).trans hs.2.2) k σ hsp
  exact hb.trans (oscillation_inverse_time_budget hT le_rfl hk)
end UnitaryProducts.PaperProof
