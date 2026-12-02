-- Prove2me | solution 1 for UnitaryProducts.PaperProof.exists_odd_odd_resonant_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:00.086468+00:00
-- url     : https://prove2.me/submissions/b595ea5e-b382-4db9-9660-6d1a4fd59904

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (ω : ℝ) (T m : ℕ), a < ω ∧ ω < b ∧ 0 < T ∧ Odd T ∧
      (T : ℝ) * ω = (2 * m + 1) * π := by
  obtain ⟨n, hnlarge⟩ := exists_nat_gt (3 * π / (b - a))
  let T := 2 * n + 1
  have hnT : n ≤ T := by dsimp only [T]; omega
  have hTlarge : 3 * π / (b - a) < T :=
    hnlarge.trans_le (Nat.cast_le.mpr hnT)
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hTreal : 0 < (T : ℝ) := (by positivity : (0 : ℝ) < 3 * π / (b - a)).trans hTlarge
  have hT : 0 < T := Nat.cast_pos.mp hTreal
  have hlarge : 3 * π < (T : ℝ) * (b - a) := (div_lt_iff₀ hgap).mp hTlarge
  let m := ⌈a * T / (2 * π)⌉₊
  have hmlo : a * T ≤ (m : ℝ) * (2 * π) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Nat.le_ceil _)
  have hmhi : (m : ℝ) * (2 * π) < a * T + 2 * π := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * T / (2 * π))
    have h' := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 * π)
    have he : (a * (T : ℝ) / (2 * π) + 1) * (2 * π) = a * T + 2 * π := by
      field_simp
    simpa only [he] using h'
  let ω := (2 * (m : ℝ) + 1) * π / T
  have hlo : a < ω := by
    apply (lt_div_iff₀ hTreal).mpr
    linarith [pi_pos]
  have hhi : ω < b := by
    apply (div_lt_iff₀ hTreal).mpr
    have halgebra : (T : ℝ) * (b - a) = b * T - a * T := by ring
    rw [halgebra] at hlarge
    linarith
  refine ⟨ω, T, m, hlo, hhi, hT, ⟨n, by dsimp only [T]⟩, ?_⟩
  dsimp only [ω]
  field_simp [hTreal.ne']
end UnitaryProducts.PaperProof
