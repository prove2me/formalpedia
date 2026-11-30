-- Prove2me | solution 1 for BN.isCompletelyPositive_M_of_open_halfplane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:01.280808+00:00
-- url     : https://prove2.me/submissions/af01b94e-5ecf-47f8-a7bf-e5818bbd1069

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_c7.hex_64.Thm_BN_isCompletelyPositive_M_of_nonneg_inners
import Theorems.hex_11.hex_54.Thm_BN_isCompletelyPositive_M_of_unique_minimizer
import Theorems.hex_3b.hex_94.Thm_BN_exists_supporting_minimizer
import Theorems.hex_77.hex_b7.Thm_BN_isCompletelyPositive_M_of_tied_minimizers

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ)
    (hnz : ∀ i, z i ≠ 0)
    (hopen : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ i, 0 < w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) := by
  by_cases hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j
  · exact isCompletelyPositive_M_of_nonneg_inners z hnn
  · push Not at hnn
    haveI : Nonempty n := ⟨hnn.choose⟩
    obtain ⟨w, hw0, hw⟩ := hopen
    obtain ⟨i0, hside⟩ := exists_supporting_minimizer z hnz hw0 hw
    by_cases huniq : ∀ i, det2 (normalize (z i0)) (z i) = 0 → i = i0
    · exact isCompletelyPositive_M_of_unique_minimizer z hnz ⟨w, hw0, hw⟩ hnn i0 hside huniq
    · exact isCompletelyPositive_M_of_tied_minimizers z hnz ⟨w, hw0, hw⟩ hnn i0 hside huniq
end BN
