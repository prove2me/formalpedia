-- Prove2me | solution 1 for BN.det_MX_snoc_y_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:51.794353+00:00
-- url     : https://prove2.me/submissions/d6199ac7-bb19-4991-999c-3edb2d1f896e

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
import Theorems.hex_46.hex_34.Thm_BN_det_MX_snoc_y_eq_sum
import Theorems.hex_a8.hex_3f.Thm_BN_det_elimGramZY_submatrix_factor
import Theorems.hex_ae.hex_12.Thm_BN_det_elimKernelMinorZY_compl_nonneg
import Theorems.hex_d2.hex_4c.Thm_BN_elimIDiag_nonneg
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos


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
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {m : ℕ} {e : Fin m → Fin k} (he : StrictMono e) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) (hjlt : ∀ i, e i ≤ jidx) :
    0 ≤ ((M (Xconfig s t ρ x)).submatrix
        (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx)).det := by
  rw [det_MX_snoc_y_eq_sum s t ρ x hs ht hρ e he.injective hj]
  refine sum_nonneg fun S _ ↦ mul_nonneg
      (prod_nonneg fun i _ ↦
        elimIDiag_nonneg s (configD t ρ x) hs
          (fun i ↦ (configD_pos t hρ x i).le) e i) ?_
  have hf := det_elimGramZY_submatrix_factor s t (ρ ℓ) (x ℓ) e jidx S
  rw [hf]
  refine mul_nonneg (mul_nonneg
      (prod_nonneg fun i _ ↦ by
        split_ifs
        · exact (hρ ℓ).le
        · exact (hs _).le)
      (prod_nonneg fun _ _ ↦ (hs _).le))
    (det_elimKernelMinorZY_compl_nonneg t ht hmono (x ℓ) (hx ℓ)
      he.monotone hjlt S)
end BN
