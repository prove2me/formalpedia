-- Prove2me | Definitions.hex_9e.hex_91.Def_Sensitivity213981Formal_Supplement_GradedPositiveBoundary
-- name    : Sensitivity213981Formal_Supplement_GradedPositiveBoundary
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T18:16:27.079078+00:00
-- url     : https://prove2.me/theorems/9e915104-f306-4fed-9de0-8b4efffd871c
-- title:
--   Supplement Graded Positive Boundary — sensitivity certificate definitions
-- statement:
--   The definitions for Graded Positive Boundary in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundPositive.rawB`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; GradedPositiveBoundary.lean, lines 1–377.

import Definitions.hex_ee.hex_ce.Def_Sensitivity213981Formal_GradedPositiveBoundary
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_46.hex_7d.Def_Sensitivity213981Formal_ProfileClosures
import Definitions.hex_04.hex_9b.Def_Sensitivity213981Formal_RecursiveLowerBounds
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Sensitivity213981Formal
section
/-
Actual positive-boundary transfer for equal-target graded rows.
Every guard count and bit flip below uses the concrete guarded construction.
This is one part of the upper transfer, not a complete seed proof.
-/


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

namespace ThreeBoundPositive
open OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles
open scoped BigOperators Classical
noncomputable section

variable {L I V : Type} [Preorder L] [Fintype I] [Fintype V]











































def rawB (S : Stage L I V) (t : L → ℕ → L) (i j : L)
    (degree a : ℕ) (b : ℕ → ℕ) : ℕ :=
  (Finset.range (S.tolerance j+1)).sup fun d =>
    2*b d + if d+1 ≤  S.tolerance i ∧ t i (d+1) ≤  t j d then 0 else (degree-d)*a



end
end ThreeBoundPositive






end
end Sensitivity213981Formal


