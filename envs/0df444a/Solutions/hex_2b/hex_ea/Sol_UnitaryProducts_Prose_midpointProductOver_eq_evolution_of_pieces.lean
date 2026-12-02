-- Prove2me | solution 1 for UnitaryProducts.Prose.midpointProductOver_eq_evolution_of_pieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:03.790653+00:00
-- url     : https://prove2.me/submissions/1efa8774-009a-482b-b7d5-43de89eab638

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_83.hex_a3.Thm_UnitaryProducts_Prose_pieceProduct_eq_evolution_of_pieces
public import Theorems.hex_d1.hex_06.Thm_UnitaryProducts_Paper_midpointProductOver_eq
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
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A K : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hA : ∀ x ∈ Icc (0 : ℝ) 1, (A x).IsHermitian)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, (K x).IsHermitian) (n : ℕ) (s : ℕ → ℝ)
    (hs : Monotone s ∧ s 0 = 0 ∧ s n = 1)
    (hpieces : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      K x = A ((s j + s (j + 1)) / 2)) :
    ∃ U : ℝ → 𝕄, Paper.IsEvolution (fun t ↦ K (t / T)) U 0 T ∧
      Paper.midpointProductOver A T n s = U T := by
  have ht : Monotone (fun j ↦ T * s j) ∧ T * s 0 = 0 ∧ T * s n = T :=
    ⟨fun i j hij ↦ mul_le_mul_of_nonneg_left (hs.1 hij) hT.le,
      by rw [hs.2.1, mul_zero], by rw [hs.2.2, mul_one]⟩
  obtain ⟨U, hU, he⟩ := pieceProduct_eq_evolution_of_pieces hT
    (fun x hx ↦ hK (x / T) ⟨div_nonneg hx.1 hT.le, (div_le_one hT).mpr hx.2⟩)
    n (fun j ↦ T * s j) ht (fun j ↦ A ((s j + s (j + 1)) / 2))
    (fun j hj ↦ hA _ ⟨by linarith [hs.2.1 ▸ hs.1 (Nat.zero_le j), hs.1 (Nat.le_succ j)],
      by linarith [hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt hj), hs.1 (Nat.le_succ j)]⟩)
    (fun j hj x hx ↦ hpieces j hj (x / T)
      ⟨(lt_div_iff₀ hT).mpr (by simpa [mul_comm] using hx.1),
        (div_lt_iff₀ hT).mpr (by simpa [mul_comm] using hx.2)⟩)
  exact ⟨U, hU, (Paper.midpointProductOver_eq A T n s).trans he⟩
end UnitaryProducts.Prose
