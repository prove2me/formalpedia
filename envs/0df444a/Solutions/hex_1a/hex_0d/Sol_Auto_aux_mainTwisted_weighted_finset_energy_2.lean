-- Prove2me | solution 2 for Auto.aux_mainTwisted_weighted_finset_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:56:43.12478+00:00
-- url     : https://prove2.me/submissions/26e8a6f8-e501-4952-b00b-38b1e2c4b515

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution {ι : Type*} [Fintype ι] {J : ℕ}
    (a : ι → Fin J → ℝ≥0∞) (v B : ι → ℝ≥0∞) (P : ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvt : ∀ i, v i ≠ ∞)
    (henergy : ∀ i, ∑ j, (a i j) ^ 2 ≤ B i * P) :
    ∑ j, (∑ i, a i j) ^ 2 ≤
      (∑ i, (v i)⁻¹) * ((∑ i, v i * B i) * P) := by
  let u : ι → ℝ≥0∞ := fun i ↦ (v i)⁻¹
  let e : ι → Fin J → ℝ≥0∞ := fun i j ↦ v i * (a i j) ^ 2
  have hroot (i : ι) (j : Fin J) :
      a i j ≤ (u i) ^ (1 / (2 : ℝ)) * (e i j) ^ (1 / (2 : ℝ)) := by
    calc
      a i j = ((a i j) ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      _ ≤ (u i * e i j) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (by
          dsimp [u, e]
          rw [← mul_assoc, ENNReal.inv_mul_cancel (hv0 i) (hvt i), one_mul]) (by positivity)
      _ = (u i) ^ (1 / (2 : ℝ)) * (e i j) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hsquare (j : Fin J) :
      (∑ i, a i j) ^ 2 ≤ (∑ i, u i) * ∑ i, e i j := by
    have hinter :
        ∑ i, a i j ≤
          (∑ i, ((u i) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ i, ((e i j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      calc
        ∑ i, a i j ≤ ∑ i, (u i) ^ (1 / (2 : ℝ)) *
            (e i j) ^ (1 / (2 : ℝ)) :=
          Finset.sum_le_sum fun i _ => hroot i j
        _ ≤ (∑ i, ((u i) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ i, ((e i j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.inner_le_Lp_mul_Lq Finset.univ
            (fun i => (u i) ^ (1 / (2 : ℝ)))
            (fun i => (e i j) ^ (1 / (2 : ℝ))) Real.HolderConjugate.two_two
    calc
      (∑ i, a i j) ^ 2 ≤
          ((∑ i, ((u i) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ i, ((e i j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' hinter 2
      _ = (∑ i, u i) * ∑ i, e i j := by
        simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  have hinner (i : ι) : ∑ j, e i j = v i * ∑ j, (a i j) ^ 2 := by
    dsimp [e]
    rw [← Finset.mul_sum]
  calc
    ∑ j, (∑ i, a i j) ^ 2 ≤ ∑ j, (∑ i, u i) * ∑ i, e i j :=
      Finset.sum_le_sum fun j _ => hsquare j
    _ = (∑ i, u i) * ∑ j, ∑ i, e i j := by rw [Finset.mul_sum]
    _ = (∑ i, u i) * ∑ i, ∑ j, e i j := by
      congr 1
      rw [Finset.sum_comm]
    _ = (∑ i, (v i)⁻¹) * ∑ i, v i * ∑ j, (a i j) ^ 2 := by
      dsimp [u]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ ≤ (∑ i, (v i)⁻¹) * (∑ i, (v i * B i) * P) := by
      have hterm (i : ι) : v i * ∑ j, (a i j) ^ 2 ≤ (v i * B i) * P := by
        calc
          v i * ∑ j, (a i j) ^ 2 ≤ v i * (B i * P) :=
            mul_le_mul_right (henergy i) (v i)
          _ = (v i * B i) * P := by ring
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      exact hterm i
    _ = (∑ i, (v i)⁻¹) * ((∑ i, v i * B i) * P) := by
      congr 1
      simpa using
        (Finset.sum_mul Finset.univ (fun i : ι => v i * B i) P).symm
end Auto
