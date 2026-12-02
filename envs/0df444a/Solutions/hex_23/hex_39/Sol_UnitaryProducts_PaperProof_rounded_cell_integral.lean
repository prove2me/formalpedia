-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_cell_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:17.823554+00:00
-- url     : https://prove2.me/submissions/ce2c2dd7-f4eb-48e0-b730-1e629333c75a

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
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
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄) {T j : ℕ} (hj : j < T) :
    (∫ t in (j : ℝ)..(j + 1 : ℝ), H ((⌊t + 1 / 2⌋ : ℝ) / T)) =
      (1 / 2 : ℝ) • (H ((j : ℝ) / T) + H ((j + 1 : ℝ) / T)) := by
  let G := fun t : ℝ ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)
  have hglobal : IntervalIntegrable G volume 0 T :=
    (rounded_hamiltonian_regulated H T).intervalIntegrable_on (Nat.cast_nonneg T)
  have hjT : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
  have hl : IntervalIntegrable G volume j (j + 1 / 2) := by
    apply hglobal.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le (Nat.cast_nonneg T)]
    exact Icc_subset_Icc (Nat.cast_nonneg j) (by linarith)
  have hr : IntervalIntegrable G volume (j + 1 / 2) (j + 1) := by
    apply hglobal.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le (Nat.cast_nonneg T)]
    exact Icc_subset_Icc (by positivity) hjT
  have hleft : (∫ t in (j : ℝ)..(j + 1 / 2), G t) = (1 / 2 : ℝ) • H ((j : ℝ) / T) := by
    calc
      _ = ∫ _t in (j : ℝ)..(j + 1 / 2), H ((j : ℝ) / T) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne ((j : ℝ) + 1 / 2)] with t hne
        intro ht
        rw [uIoc_of_le (by linarith)] at ht
        have hfloor : ⌊t + 1 / 2⌋ = (j : ℤ) := by
          apply Int.floor_eq_iff.mpr
          simp only [Int.cast_natCast]
          constructor <;> linarith [ht.1, ht.2, (lt_of_le_of_ne ht.2 hne)]
        simp only [G, hfloor, Int.cast_natCast]
      _ = _ := by rw [intervalIntegral.integral_const]; congr 1; ring
  have hright : (∫ t in ((j : ℝ) + 1 / 2)..(j + 1), G t) =
      (1 / 2 : ℝ) • H ((j + 1 : ℝ) / T) := by
    calc
      _ = ∫ _t in ((j : ℝ) + 1 / 2)..(j + 1), H ((j + 1 : ℝ) / T) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        have hfloor : ⌊t + 1 / 2⌋ = (j : ℤ) + 1 := by
          apply Int.floor_eq_iff.mpr
          simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
          constructor <;> linarith [ht.1, ht.2]
        simp only [G, hfloor, Int.cast_add, Int.cast_natCast, Int.cast_one]
      _ = _ := by rw [intervalIntegral.integral_const]; congr 1; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hleft, hright, smul_add]
end UnitaryProducts.PaperProof
