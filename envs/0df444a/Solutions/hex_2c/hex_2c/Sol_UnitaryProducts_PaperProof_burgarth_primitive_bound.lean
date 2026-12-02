-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_primitive_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:39.89084+00:00
-- url     : https://prove2.me/submissions/b646ba32-b964-443c-98a0-1d873bb5bca9

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_56.hex_28.Thm_UnitaryProducts_PaperProof_primitive_cell_bound
public import Theorems.hex_7e.hex_2f.Thm_UnitaryProducts_Paper_rounded_hamiltonian_error_chain
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_a1.hex_6c.Thm_UnitaryProducts_Prose_quadrature_integral_partition
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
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
theorem _root_.solution {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖∫ u in (0 : ℝ)..t, H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)‖ ≤
      (3 * L / 4 + D / 2) / T := by
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num))
  have hL0 : 0 ≤ L := by
    have h := hlip 0 (by norm_num) 1 (by norm_num)
    simpa only [sub_zero, abs_one, mul_one] using (norm_nonneg _).trans h
  let R := fun u : ℝ ↦ H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hKc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hHc.comp (continuous_id.div_const (T : ℝ)).continuousOn
      (fun _ ht ↦ ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
  have hRi : IntervalIntegrable R volume 0 T :=
    ((Prose.regulated_of_continuousOn hKc).intervalIntegrable_on hTr.le).sub
      ((rounded_hamiltonian_regulated H T).intervalIntegrable_on hTr.le)
  let n : ℕ := ⌊t⌋₊
  have hnlo : (n : ℝ) ≤ t := Nat.floor_le ht.1
  have hnhi : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hnT : n ≤ T := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono ht.2
  have hni : IntervalIntegrable R volume 0 n := by
    apply hRi.mono_set
    rw [uIcc_of_le (Nat.cast_nonneg n), uIcc_of_le hTr.le]
    exact Icc_subset_Icc le_rfl (Nat.cast_le.mpr hnT)
  have hti : IntervalIntegrable R volume n t := by
    apply hRi.mono_set
    rw [uIcc_of_le hnlo, uIcc_of_le hTr.le]
    exact Icc_subset_Icc (Nat.cast_nonneg n) ht.2
  have hprefix : ‖∫ u in (0 : ℝ)..n, R u‖ ≤ 3 * L / (4 * T) := by
    rw [← quadrature_integral_partition n hni]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖∫ u in (0 : ℝ)..1, R ((j : ℝ) + u)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, 3 * L / (4 * (T : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hbound := primitive_cell_bound hT
          ((Finset.mem_range.mp hj).trans_le hnT) hd hD hlip
        have hchange := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) R (j : ℝ)
        simp only [add_zero] at hchange
        rw [hchange]
        exact hbound
      _ = (n : ℝ) * (3 * L / (4 * (T : ℝ) ^ 2)) := by simp
      _ ≤ (T : ℝ) * (3 * L / (4 * (T : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnT) (by positivity)
      _ = 3 * L / (4 * T) := by field_simp
  have hpartial : ‖∫ u in (n : ℝ)..t, R u‖ ≤ D / (2 * T) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := R)
      (a := (n : ℝ)) (b := t) (C := D / (2 * T)) (by
        intro u hu
        rw [uIoc_of_le hnlo] at hu
        have huT : u ∈ Icc (0 : ℝ) T := ⟨(Nat.cast_nonneg n).trans hu.1.le, hu.2.trans ht.2⟩
        simpa only [R, norm_sub_rev] using
          ((rounded_hamiltonian_error_chain hd hD huT).1.trans
            (rounded_hamiltonian_error_chain hd hD huT).2))
    rw [abs_of_nonneg (sub_nonneg.mpr hnlo)] at hb
    exact hb.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  change ‖∫ u in (0 : ℝ)..t, R u‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hni hti]
  exact (norm_add_le _ _).trans ((add_le_add hprefix hpartial).trans_eq (by ring))
end UnitaryProducts.PaperProof
