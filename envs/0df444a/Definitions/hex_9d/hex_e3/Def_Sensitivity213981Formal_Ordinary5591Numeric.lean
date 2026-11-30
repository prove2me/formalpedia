-- Prove2me | Definitions.hex_9d.hex_e3.Def_Sensitivity213981Formal_Ordinary5591Numeric
-- name    : Sensitivity213981Formal_Ordinary5591Numeric
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T20:42:57.884537+00:00
-- url     : https://prove2.me/theorems/9de38f19-6fac-4837-8c54-233431846d5c
-- title:
--   Ordinary5591 Numeric — sensitivity certificate definitions
-- statement:
--   The definitions for Ordinary5591 Numeric in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundOrdinary5591.booleanOrdinaryCase`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Ordinary5591Numeric.lean, lines 1–135.

import Definitions.hex_d5.hex_c3.Def_Sensitivity213981Formal_HeadCostExpressions
import Definitions.hex_20.hex_13.Def_Sensitivity213981Formal_MinmaxEntryMatch
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_35.hex_e9.Def_Sensitivity213981Formal_Ordinary5591Caps
import Definitions.hex_22.hex_77.Def_Sensitivity213981Formal_OrdinaryParentBridge
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Sensitivity213981Formal
section
/- Exact expression and actual Boolean semantics of the 5591 ordinary branch. -/


set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
set_option linter.unusedSectionVars false

namespace ThreeBoundOrdinary5591
open _root_.OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles ThreeBoundPositive
open ThreeBoundConditional ThreeBoundNumeric ThreeBoundFullProfile
open scoped Classical
noncomputable section
variable {n k : ℕ} {I : Type} [Fintype I]

def booleanOrdinaryCase (q m u : ℕ) : OrdinaryCase :=
  let low := (u*m+u.choose 2)-q*u
  ⟨u,candidateTotalCap q m u,m*(q+1)-m.choose 2,
    min (m.choose 2) (2*m),low,low-u,markedCap q m⟩













end
end ThreeBoundOrdinary5591





end
end Sensitivity213981Formal


