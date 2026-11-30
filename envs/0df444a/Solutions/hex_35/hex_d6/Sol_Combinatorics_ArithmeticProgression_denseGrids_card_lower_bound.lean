-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.denseGrids_card_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:06.221846+00:00
-- url     : https://prove2.me/submissions/f00188a6-25f9-4ae4-9943-cbe275e19062

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_a9.hex_1d.Thm_Combinatorics_ArithmeticProgression_card_grids_le
public import Theorems.hex_e5.hex_1a.Thm_Combinatorics_ArithmeticProgression_card_gridIncidences_upper_bound
public import Theorems.hex_df.hex_39.Thm_Combinatorics_ArithmeticProgression_card_gridIncidences_lower_bound
public import Theorems.hex_39.hex_b9.Thm_Combinatorics_ArithmeticProgression_card_inter_interior

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (δ : ℝ) (hδ : 0 < δ) (m n D W : ℕ)
    (hm : 0 < m) (hW : m * D ≤ W) (hWsmall : 8 * W ≤ δ * n)
    (A : Finset ℕ) (hAn : A ⊆ range n) (hA : δ * n ≤ #A) :
    δ / 4 * n * D ≤ #(denseGrids (δ / 2) m n D A) := by
  have hinter : δ * n - 2 * W ≤ (#(A ∩ Icc W (n - W)) : ℝ) := by
    have hcast : (#A : ℝ) ≤ #(A ∩ Icc W (n - W)) + 2 * W := by
      exact_mod_cast card_inter_interior n W A hAn
    linarith
  have hchain :
      (δ * n - 2 * W) * D * m ≤
        δ / 2 * m * ((n : ℝ) * D) + m * #(denseGrids (δ / 2) m n D A) := by
    refine le_trans ?_
      ((card_gridIncidences_upper_bound (δ / 2) (by positivity) m n D A).trans
        (add_le_add ?_ le_rfl))
    · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinter ?_) ?_) ?_
      · positivity
      · positivity
      · exact_mod_cast card_gridIncidences_lower_bound m n D W hW A hAn
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast card_grids_le m n D
  nlinarith [hchain, (by positivity : (0 : ℝ) ≤ (D : ℝ) * m),
    (by exact_mod_cast hm : (0 : ℝ) < m)]
end Combinatorics.ArithmeticProgression
