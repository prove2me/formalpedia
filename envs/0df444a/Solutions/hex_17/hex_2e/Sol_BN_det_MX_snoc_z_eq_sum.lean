-- Prove2me | solution 1 for BN.det_MX_snoc_z_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:42:51.938509+00:00
-- url     : https://prove2.me/submissions/abbc5e4f-5618-4eb1-bb74-d2d2d218d8dc

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_6c.hex_06.Thm_BN_det_add_diagonal_eq_sum_subset
import Theorems.hex_22.hex_2b.Thm_BN_elimIDiag_eq_zero_of_not_mem
import Theorems.hex_5e.hex_d8.Thm_BN_MX_snoc_z_eq_gram_add_diag
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {αidx jidx : Fin k}
    (hα : αidx ∉ Set.range e) (hj : jidx ∉ Set.range e) :
    ((M (Xconfig s t ρ x)).submatrix
        (idxZ (p := p) ∘ elimSnoc e αidx) (idxZ (p := p) ∘ elimSnoc e jidx)).det =
      ∑ S ∈ (elimI m).powerset,
        (∏ i ∈ S, elimIDiag s (configD t ρ x) e i) *
          ((elimGramZZ s t e αidx jidx +
              diagonal (elimLastDiag s (configD t ρ x) αidx jidx)).submatrix
            (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ)
            (Subtype.val)).det := by
  rw [MX_snoc_z_eq_gram_add_diag s t ρ x hs ht hρ e he hα hj]
  have hrearr :
      elimGramZZ s t e αidx jidx +
          diagonal (elimIDiag s (configD t ρ x) e) +
            diagonal (elimLastDiag s (configD t ρ x) αidx jidx) =
        elimGramZZ s t e αidx jidx +
            diagonal (elimLastDiag s (configD t ρ x) αidx jidx) +
          diagonal (elimIDiag s (configD t ρ x) e) := by
    abel
  rw [hrearr, det_add_diagonal_eq_sum_subset _ _ (elimI m)]
  intro a ha
  exact elimIDiag_eq_zero_of_not_mem s (configD t ρ x) e ha
end BN
