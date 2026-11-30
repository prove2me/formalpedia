-- Prove2me | solution 1 for Auto.aux_lMultiplier_vertical_block_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:49.86477+00:00
-- url     : https://prove2.me/submissions/884d6547-cfc2-4e00-99d1-fe0a30d203a4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c6.hex_9b.Thm_Auto_aux_lMultiplier_vertical_eq
public import Theorems.hex_c8.hex_06.Thm_Auto_aux_int_natAbs_le_iff
public import Theorems.hex_b8.hex_8b.Thm_Auto_aux_sum_Ico_int_telescope

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    ∑ x ∈ aux_lMultiplierVerticalIndices (geometricDelta γ), aux_lMultiplierTerm γ i j x =
      lMultiplierAtScale γ (γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
      lMultiplierAtScale γ (γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j := by
  classical
  let D := geometricDelta γ
  let F : ℤ → RealPlane → ℝ := fun l =>
    lMultiplierAtScale γ (γ.scales i 1 (j + l - 1)) i j
  calc
    ∑ x ∈ aux_lMultiplierVerticalIndices D, aux_lMultiplierTerm γ i j x =
        ∑ l ∈ Finset.Icc (-(D : ℤ)) D, aux_lMultiplierTerm γ i j (0, l) := by
      unfold aux_lMultiplierVerticalIndices
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact congrArg Prod.snd hab
    _ = ∑ l ∈ Finset.Icc (-(D : ℤ)) D, (F l - F (l + 1)) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hmem : (0, l) ∈ multiplierIndexSet γ := by
        change (0 ≠ 0 ∧ l = 0) ∨ (0 = 0 ∧ l.natAbs ≤ D)
        refine Or.inr ⟨rfl, (aux_int_natAbs_le_iff l D).mpr ?_⟩
        exact Finset.mem_Icc.mp hl
      simp only [aux_lMultiplierTerm, hmem, ↓reduceDIte]
      convert aux_lMultiplier_vertical_eq γ ⟨(0, l), hmem⟩ i j rfl using 1;
        simp [F]; congr 3; omega
    _ = ∑ l ∈ Finset.Ico (-(D : ℤ)) ((D : ℤ) + 1), (F l - F (l + 1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc (-(D : ℤ)) D]
    _ = F (-(D : ℤ)) - F ((-(D : ℤ)) + ((2 * D + 1 : ℕ) : ℤ)) := by
      have hlen : (-(D : ℤ)) + ((2 * D + 1 : ℕ) : ℤ) = (D : ℤ) + 1 := by
        push_cast
        ring
      rw [← hlen]
      exact aux_sum_Ico_int_telescope F (-(D : ℤ)) (2 * D + 1)
    _ = F (-(D : ℤ)) - F ((D : ℤ) + 1) := by congr 2; omega
    _ = _ := by
      simp [F]
      congr 3; omega
end Auto
