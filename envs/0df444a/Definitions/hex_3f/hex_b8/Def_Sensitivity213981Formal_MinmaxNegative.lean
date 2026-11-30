-- Prove2me | Definitions.hex_3f.hex_b8.Def_Sensitivity213981Formal_MinmaxNegative
-- name    : Sensitivity213981Formal_MinmaxNegative
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T20:24:10.202583+00:00
-- url     : https://prove2.me/theorems/3fb85e04-06e5-4253-908f-97030267d19c
-- title:
--   Minmax Negative — sensitivity certificate definitions
-- statement:
--   The definitions for Minmax Negative in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `ThreeBoundMinmaxCover.negativeTier`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; MinmaxNegative.lean, lines 1–98.

import Definitions.hex_3a.hex_77.Def_Sensitivity213981Formal_ActualCapPrefix
import Definitions.hex_5d.hex_78.Def_Sensitivity213981Formal_ActualPrefixCaps
import Definitions.hex_05.hex_8e.Def_Sensitivity213981Formal_GlobalAccounting
import Definitions.hex_30.hex_e6.Def_Sensitivity213981Formal_GradedCandidates
import Definitions.hex_d5.hex_c3.Def_Sensitivity213981Formal_HeadCostExpressions
import Definitions.hex_20.hex_13.Def_Sensitivity213981Formal_MinmaxEntryMatch
import Definitions.hex_59.hex_82.Def_Sensitivity213981Formal_MinmaxExpressions
import Definitions.hex_c3.hex_35.Def_Sensitivity213981Formal_MinmaxGlobalCover
import Definitions.hex_57.hex_71.Def_Sensitivity213981Formal_MinmaxPrefixCaps
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_2a.hex_c7.Def_Sensitivity213981Formal_NumericAdmissibility
import Definitions.hex_d5.hex_82.Def_Sensitivity213981Formal_Q2EnumerationBridge
import Definitions.hex_55.hex_f6.Def_Sensitivity213981Formal_Q2RawExpressions
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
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
/- Negative target repairs and cumulative tier allocation for min/max. -/


set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace ThreeBoundMinmaxCover
open _root_.OAI.Paper320 _root_.Sensitivity213981Formal.OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles ThreeBoundPositive
open ThreeBoundMinmaxTransfer ThreeBoundMinmaxCandidates ThreeBoundMinmaxHeads
open scoped Classical BigOperators
noncomputable section
variable {L I V : Type} [LinearOrder L] [Fintype I] [Fintype V]



def negativeTier (S : Stage L I V) (F : L → (I → Bool) → Bool)
    (t u : ℕ → L) (j : L) (x : ((V × Bool) × I) → Bool) (b : ℕ) : Finset V :=
  (negativeTargets S F t u j x).filter fun w => (failed S F j x w).card=b









end
end ThreeBoundMinmaxCover



end
end Sensitivity213981Formal


