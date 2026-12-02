-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncBits_error_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:15.348444+00:00
-- url     : https://prove2.me/submissions/a7690a8a-aa47-48eb-88da-8be1b0339ca4

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_7b.hex_e7.Thm_UnitaryProducts_Prose_bit_fraction_lt_one
public import Theorems.hex_7d.hex_ad.Thm_UnitaryProducts_Prose_truncBits_mem_uIcc
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem truncBits_abs_loss (k : ℕ) (x : ℝ) :
    |truncBits k x| ≤ |x| ∧ |x - truncBits k x| = |x| - |truncBits k x| := by
  rcases mem_uIcc.mp (Prose.truncBits_mem_uIcc k x) with h | h
  · have hx : 0 ≤ x := h.1.trans h.2
    simp only [abs_of_nonneg hx, abs_of_nonneg h.1,
      abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact ⟨h.2, trivial⟩
  · have hx : x ≤ 0 := h.1.trans h.2
    simp only [abs_of_nonpos hx, abs_of_nonpos h.2,
      abs_of_nonpos (sub_nonpos.mpr h.1)]
    constructor <;> linarith
private theorem truncBits_error_lt (k : ℕ) (x : ℝ) :
    |x - truncBits k x| < ((2 : ℝ) ^ k)⁻¹ := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have habs : |truncBits k x| = truncBits k |x| := by
    rcases mem_uIcc.mp (Prose.truncBits_mem_uIcc k x) with h | h
    · rw [abs_of_nonneg (h.1.trans h.2), abs_of_nonneg h.1]
    · rw [abs_of_nonpos (h.1.trans h.2), abs_of_nonpos h.2, truncBits_neg]
  rw [(truncBits_abs_loss k x).2, habs, truncBits, level, if_pos (abs_nonneg x)]
  calc
    |x| - (⌊(2 : ℝ) ^ k * |x|⌋ : ℝ) / 2 ^ k =
        ((2 : ℝ) ^ k * |x| - (⌊(2 : ℝ) ^ k * |x|⌋ : ℝ)) / 2 ^ k := by
      field_simp
    _ < 1 / (2 : ℝ) ^ k :=
      (div_lt_div_iff_of_pos_right hp).2 (Prose.bit_fraction_lt_one k x)
    _ = ((2 : ℝ) ^ k)⁻¹ := one_div _
end UnitaryProducts.PaperProof
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (k : ℕ) (x : ℝ) :
    |x - truncBits k x| = |x| - |truncBits k x| ∧
      |x| - |truncBits k x| < ((2 : ℝ)^k)⁻¹ := by
  have hloss := (truncBits_abs_loss k x).2
  exact ⟨hloss, hloss ▸ truncBits_error_lt k x⟩
end UnitaryProducts.PaperProof
