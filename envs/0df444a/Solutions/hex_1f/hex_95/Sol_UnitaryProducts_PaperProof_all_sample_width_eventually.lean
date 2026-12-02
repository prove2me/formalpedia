-- Prove2me | solution 1 for UnitaryProducts.PaperProof.all_sample_width_eventually
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:17.484681+00:00
-- url     : https://prove2.me/submissions/f839d00a-89bc-4e09-8389-0727c0d14de7

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_5a.hex_84.Thm_UnitaryProducts_PaperProof_all_sample_width_of_le
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {T B w : ℝ} (hT : 0 ≤ T) (hw : 0 < w)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ j : ℕ, ∀ hjN : j ≤ N, ∀ p q,
        T / N * |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w := by
  obtain ⟨N₀, h₀⟩ := exists_nat_gt (T * (2 * B) / w)
  refine ⟨N₀ + 1, fun N hN₀ ↦ ?_⟩
  have hwidth : T * (2 * B) ≤ (N : ℝ) * w :=
    (div_le_iff₀ hw).mp (h₀.le.trans (Nat.cast_le.mpr (show N₀ ≤ N by omega)))
  apply all_sample_width_of_le H hH (2 * B) w T N (by omega) _ hT hwidth
  intro s hs p q
  letI : NeZero d := ⟨p.pos.ne'⟩
  have he (i : Fin d) :=
    (spectrum.norm_le_norm_of_mem ((hH s hs).eigenvalues_mem_spectrum_real i)).trans (hB s hs)
  simpa only [Real.norm_eq_abs, two_mul] using norm_sub_le_of_le (he p) (he q)
end UnitaryProducts.PaperProof
