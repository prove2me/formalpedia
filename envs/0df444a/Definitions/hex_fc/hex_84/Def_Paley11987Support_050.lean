-- Prove2me | Definitions.hex_fc.hex_84.Def_Paley11987Support_050
-- name    : Paley11987Support_050
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-23T03:20:35.010184+00:00
-- url     : https://prove2.me/theorems/fc845c7c-f5fc-4b0c-949b-0871cafe488a
-- title:
--   Validity of the recorded recipes
-- statement:
--   Provides the structural validity proofs needed to use each of the four fixed recipe arrays as a typed stage recipe.
--
--   **Formalization Note.** This is the definition interface for the supplied proof module FiniteProfile11987ExtraFacts.
-- source:
--   User-supplied paley11987_complete_proof.zip, SHA256 fe0ca82767dc3fbdfbd49761a4a7746918039d0c0c741580ac5685bce3104dd7; source module FiniteProfile11987ExtraFacts, SHA256 71222e3cba2dd952d06a6e275c45ff0a20474d5483ef9f067f5e3b5d1101addc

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
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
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
import Definitions.hex_8b.hex_46.Def_Paley11987Support_000
import Definitions.hex_a7.hex_ba.Def_Paley11987Support_001
import Definitions.hex_32.hex_33.Def_Paley11987Support_002
import Definitions.hex_f9.hex_79.Def_Paley11987Support_003
import Definitions.hex_68.hex_ff.Def_Paley11987Support_004
import Definitions.hex_1b.hex_bf.Def_Paley11987Support_005
import Definitions.hex_51.hex_55.Def_Paley11987Support_006
import Definitions.hex_5e.hex_75.Def_Paley11987Support_007
import Definitions.hex_79.hex_0d.Def_Paley11987Support_008
import Definitions.hex_ca.hex_51.Def_Paley11987Support_009
import Definitions.hex_00.hex_ae.Def_Paley11987Support_010
import Definitions.hex_3d.hex_61.Def_Paley11987Support_011
import Definitions.hex_d8.hex_ed.Def_Paley11987Support_012
import Definitions.hex_f3.hex_15.Def_Paley11987Support_013
import Definitions.hex_7c.hex_09.Def_Paley11987Support_014
import Definitions.hex_fd.hex_1f.Def_Paley11987Support_015
import Definitions.hex_9b.hex_d8.Def_Paley11987Support_016
import Definitions.hex_4e.hex_47.Def_Paley11987Support_017
import Definitions.hex_0f.hex_91.Def_Paley11987Support_018
import Definitions.hex_c2.hex_d7.Def_Paley11987Support_019
import Definitions.hex_ec.hex_e2.Def_Paley11987Support_020
import Definitions.hex_30.hex_d2.Def_Paley11987Support_021
import Definitions.hex_39.hex_11.Def_Paley11987Support_022
import Definitions.hex_1d.hex_e8.Def_Paley11987Support_023
import Definitions.hex_f1.hex_9f.Def_Paley11987Support_024
import Definitions.hex_35.hex_a6.Def_Paley11987Support_025
import Definitions.hex_0f.hex_ec.Def_Paley11987Support_026
import Definitions.hex_ca.hex_93.Def_Paley11987Support_027
import Definitions.hex_f9.hex_13.Def_Paley11987Support_028
import Definitions.hex_1d.hex_56.Def_Paley11987Support_029
import Definitions.hex_9a.hex_a4.Def_Paley11987Support_030
import Definitions.hex_17.hex_2f.Def_Paley11987Support_031
import Definitions.hex_87.hex_04.Def_Paley11987Support_032
import Definitions.hex_c5.hex_f7.Def_Paley11987Support_033
import Definitions.hex_4e.hex_23.Def_Paley11987Support_034
import Definitions.hex_2a.hex_5d.Def_Paley11987Support_035
import Definitions.hex_05.hex_2a.Def_Paley11987Support_036
import Definitions.hex_dd.hex_48.Def_Paley11987Support_037
import Definitions.hex_54.hex_9f.Def_Paley11987Support_038
import Definitions.hex_9f.hex_cb.Def_Paley11987Support_039
import Definitions.hex_17.hex_cf.Def_Paley11987Support_040
import Definitions.hex_ab.hex_12.Def_Paley11987Support_041
import Definitions.hex_53.hex_31.Def_Paley11987Support_042
import Definitions.hex_2f.hex_06.Def_Paley11987Support_043
import Definitions.hex_bb.hex_03.Def_Paley11987Support_044
import Definitions.hex_fb.hex_23.Def_Paley11987Support_045
import Definitions.hex_e5.hex_e1.Def_Paley11987Support_046
import Definitions.hex_3c.hex_36.Def_Paley11987Support_047
import Definitions.hex_9d.hex_85.Def_Paley11987Support_048
import Definitions.hex_fc.hex_f3.Def_Paley11987Support_049

set_option autoImplicit false
set_option Elab.async false
section z78
namespace ZP
set_option maxHeartbeats 20000000
set_option maxRecDepth 200000
theorem recipe0_valid : RecipeValid recipe0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem recipe1_valid : RecipeValid recipe1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem recipe2_valid : RecipeValid recipe2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem recipe3_valid : RecipeValid recipe3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel



























end ZP
end z78


