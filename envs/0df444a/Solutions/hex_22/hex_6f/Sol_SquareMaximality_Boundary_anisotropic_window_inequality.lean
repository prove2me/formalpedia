-- Prove2me | solution 1 for SquareMaximality.Boundary.anisotropic_window_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:06.71292+00:00
-- url     : https://prove2.me/submissions/c4b66e33-2bf9-4e9e-9d0b-df7418c41f8f

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_86.hex_5f.Thm_SquareMaximality_Boundary_horizontalSection_subset_line
import Theorems.hex_b9.hex_9f.Thm_SquareMaximality_Boundary_card_horizontalWindowStartsByColumn
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_d4.hex_e5.Thm_SquareMaximality_Boundary_window_injection_inequality
import Theorems.hex_57.hex_ab.Thm_SquareMaximality_Boundary_horizontal_window_inequality
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_cc.hex_cd.Thm_SquareMaximality_Windows_one_dimensional_window
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window


attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_runStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S p q : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) (hp : p ≤ R) (hq : q ≤ S)
    (hinj : SlidingWindowInjection R S p V) :
    (meetingRectangleWindowStarts R S p q V).card ≤
      V.card + p * horizontalInternalRunCount R S V +
        q * verticalInternalRunCount R S V := by
  rw [meetingRectangleWindowStarts, Finset.card_sigma]
  have heach : ∀ x ∈ validWindowStarts R p,
      (meetingWindowStarts S q (horizontalSection R S p V x)).card ≤
        (horizontalSection R S p V x).card +
          q * (internalRunStarts S (horizontalSection R S p V x)).card := by
    intro x hx
    exact one_dimensional_window S q (horizontalSection R S p V x)
      (horizontalSection_subset_line R S p V x) hq
  have hsum := Finset.sum_le_sum heach
  have hswap := card_horizontalWindowStartsByColumn R S p V
  have hsections :
      (∑ x ∈ validWindowStarts R p, (horizontalSection R S p V x).card) =
        (horizontalWindowStarts R S p V).card := by
    simpa [horizontalWindowStartsByColumn] using hswap
  have hinj' := window_injection_inequality R S p V hinj
  have hhoriz := horizontal_window_inequality R S p V hV hp
  calc
    (∑ x ∈ validWindowStarts R p,
        (meetingWindowStarts S q (horizontalSection R S p V x)).card) ≤
        ∑ x ∈ validWindowStarts R p,
          ((horizontalSection R S p V x).card +
            q * (internalRunStarts S (horizontalSection R S p V x)).card) := hsum
    _ = (∑ x ∈ validWindowStarts R p, (horizontalSection R S p V x).card) +
        q * ∑ x ∈ validWindowStarts R p,
          (internalRunStarts S (horizontalSection R S p V x)).card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (horizontalWindowStarts R S p V).card +
        q * verticalInternalRunCount R S V := by
      rw [hsections]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left q hinj') _
    _ ≤ (V.card + p * horizontalInternalRunCount R S V) +
        q * verticalInternalRunCount R S V := Nat.add_le_add_right hhoriz _
end SquareMaximality.Boundary
