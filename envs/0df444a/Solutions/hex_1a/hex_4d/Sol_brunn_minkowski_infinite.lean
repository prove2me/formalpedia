-- Prove2me | solution 1 for brunn_minkowski_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:30.104004+00:00
-- url     : https://prove2.me/submissions/6b44bf9f-3d98-42f9-b0ea-7d4e147cc3db

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA : volume A = ⊤) (hB : B.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_top_pow : (⊤ : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = ⊤ :=
    ENNReal.top_rpow_of_pos Nat.inv_pos_of_nat
  calc
    (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ =
        (volume (A + {hB.some}))^((d:ℝ)+1)⁻¹ := by
      simp [hA, h_top_pow]
    _ ≤ (volume (A + B))^((d:ℝ)+1)⁻¹ := by gcongr; exact singleton_subset_iff.mpr hB.some_mem
    _ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by gcongr
