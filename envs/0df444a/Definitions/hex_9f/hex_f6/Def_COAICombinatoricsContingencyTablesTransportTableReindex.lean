-- Prove2me | Definitions.hex_9f.hex_f6.Def_COAICombinatoricsContingencyTablesTransportTableReindex
-- name    : COAICombinatoricsContingencyTablesTransportTableReindex
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:05:32.776651+00:00
-- url     : https://prove2.me/theorems/9ff6ed12-aaa0-554e-9de1-628f59b4e185
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportTableReindex
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_57.hex_27.Def_COAICombinatoricsContingencyTablesModel
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace OAI

/-! # Relabeling a rectangular completion, preserving every table -/

namespace ContingencyTables

open scoped BigOperators

variable {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

def tableReindex (eI : I' ≃ I) (eJ : J' ≃ J) (r : I → ℕ) (c : J → ℕ) :
    Table r c ≃ Table (fun i => r (eI i)) (fun j => c (eJ j)) where
  toFun X := ⟨fun i j => X.val (eI i) (eJ j),
    fun i => (eJ.sum_comp (X.val (eI i))).trans (X.property.1 (eI i)),
    fun j => (eI.sum_comp (fun i => X.val i (eJ j))).trans (X.property.2 (eJ j))⟩
  invFun X := ⟨fun i j => X.val (eI.symm i) (eJ.symm j),by
    constructor
    · intro i
      rw [eJ.symm.sum_comp]
      simpa only [Equiv.apply_symm_apply] using X.property.1 (eI.symm i)
    · intro j
      exact (eI.symm.sum_comp (fun i => X.val i (eJ.symm j))).trans (by
        simpa only [Equiv.apply_symm_apply] using X.property.2 (eJ.symm j))⟩
  left_inv X := by
    apply Subtype.ext
    funext i j
    simp only [Equiv.apply_symm_apply]
  right_inv X := by
    apply Subtype.ext
    funext i j
    simp only [Equiv.symm_apply_apply]

end ContingencyTables

end OAI


