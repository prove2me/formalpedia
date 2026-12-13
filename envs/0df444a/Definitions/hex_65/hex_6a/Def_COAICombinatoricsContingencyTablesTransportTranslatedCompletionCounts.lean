-- Prove2me | Definitions.hex_65.hex_6a.Def_COAICombinatoricsContingencyTablesTransportTranslatedCompletionCounts
-- name    : COAICombinatoricsContingencyTablesTransportTranslatedCompletionCounts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:31:49.024999+00:00
-- url     : https://prove2.me/theorems/656ac0c4-bc0c-51e1-b983-76ffdf5a35b3
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportTranslatedCompletionCounts
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_e4.hex_43.Def_COAICombinatoricsContingencyTablesTransportTranslatedCompletions

namespace OAI

/-! # Symmetric accepted counts for the literal completion adjustment -/

namespace ContingencyTables.CompletionTranslation

open scoped BigOperators Classical

variable {X I J : Type*} [Fintype I] [Fintype J]

noncomputable def blockCount (R : X → Option I → ℕ) (P : X → Option J → ℕ) (x : X) : ℕ :=
  Fintype.card (Table (R x) (P x))

noncomputable def acceptedCount (R : X → Option I → ℕ) (P : X → Option J → ℕ) (x y : X) : ℕ :=
  Fintype.card (Accepted (R x) (P x) (between (R x) (R y) (P x) (P y)))

lemma blockCount_pos (R : X → Option I → ℕ) (P : X → Option J → ℕ)
    (htotal : ∀ x,(∑ i,R x i)=∑ j,P x j) (x : X) : 0 < blockCount R P x :=
  Fintype.card_pos_iff.mpr (table_nonempty (R x) (P x) (htotal x))

lemma acceptedCount_le (R : X → Option I → ℕ) (P : X → Option J → ℕ) (x y : X) :
    acceptedCount R P x y ≤ blockCount R P x :=
  Fintype.card_subtype_le _

/-- Reversibility uses the cardinality of actual accepted translations,
not a Metropolis weight-ratio oracle. -/
theorem acceptedCount_symmetric (R : X → Option I → ℕ) (P : X → Option J → ℕ)
    (htotal : ∀ x,(∑ i,R x i)=∑ j,P x j) (x y : X) :
    acceptedCount R P x y=acceptedCount R P y x := by
  have he := accepted_card_symmetric (R x) (R y) (P x) (P y)
    (between (R x) (R y) (P x) (P y))
    (between_rows (R x) (R y) (P x) (P y))
    (between_columns (R x) (R y) (P x) (P y) (htotal x) (htotal y))
  unfold acceptedCount
  rw [between_reverse (R x) (R y) (P x) (P y)]
  exact he

end ContingencyTables.CompletionTranslation

end OAI


