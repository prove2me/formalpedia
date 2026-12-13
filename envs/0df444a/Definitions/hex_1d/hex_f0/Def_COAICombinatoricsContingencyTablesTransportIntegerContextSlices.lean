-- Prove2me | Definitions.hex_1d.hex_f0.Def_COAICombinatoricsContingencyTablesTransportIntegerContextSlices
-- name    : COAICombinatoricsContingencyTablesTransportIntegerContextSlices
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:03:20.510356+00:00
-- url     : https://prove2.me/theorems/1df0f11c-5d86-5cc0-9b81-7a8a3c505aca
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportIntegerContextSlices
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_3a.hex_20.Def_COAICombinatoricsContingencyTablesTransportIntegerSliceRestriction

namespace OAI

/-! # A fixed context after a physical coordinate bijection -/

namespace ContingencyTables.IntegerWeightedTransport

open scoped BigOperators Classical
open BalancedBox

variable {C D S : Type*} [Fintype C] [Fintype D] [Fintype S]
  [DecidableEq C] [DecidableEq D] [DecidableEq S]

theorem context_slices (e : (C ⊕ D) ≃ S) (f : (S → ℕ) → ℝ)
    (mC c : C → ℕ) (mD : D → ℕ) (R : ℕ) (hc : InBox mC c)
    (hp : PositiveSlice f ((Sum.elim mC mD) ∘ e.symm) ((∑ i, c i)+R))
    (hs : RemovalSlice f ((Sum.elim mC mD) ∘ e.symm) ((∑ i, c i)+R)) :
    PositiveSlice (fun x => f ((Sum.elim c x) ∘ e.symm)) mD R ∧
      RemovalSlice (fun x => f ((Sum.elim c x) ∘ e.symm)) mD R := by
  have hpr := positiveSlice_reindex e f _ _ hp
  have hsr := removalSlice_reindex e f _ _ hs
  have hm : ((Sum.elim mC mD) ∘ e.symm) ∘ e=Sum.elim mC mD := by
    funext t
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [hm] at hpr hsr
  exact ⟨positiveSlice_fixed (fun x => f (x ∘ e.symm)) mC c mD R hc hpr,
    removalSlice_fixed (fun x => f (x ∘ e.symm)) mC c mD R hc hsr⟩

end ContingencyTables.IntegerWeightedTransport

end OAI


