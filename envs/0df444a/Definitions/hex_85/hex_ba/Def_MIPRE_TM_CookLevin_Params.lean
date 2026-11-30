-- Prove2me | Definitions.hex_85.hex_ba.Def_MIPRE_TM_CookLevin_Params
-- name    : MIPRE_TM_CookLevin_Params
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T01:07:49.344528+00:00
-- url     : https://prove2.me/theorems/85bacaff-e2ad-43d4-b52b-2d5e72ba69e9
-- title:
--   Definitions of Params: The parameters of the describer: the check circuit and the tableau length Two constants and one choice
-- statement:
--   The definitions of the module `MIPRE.TM.CookLevin.Params` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The parameters of the describer: the check circuit and the tableau length. Two constants and one choice. * `chk` is the check circuit of the interpreter machine: the truth-table circuit (`Fml.table`) of its local check predicate `checkPred U 1`, of `winCard 7 6 Sym Ctl` inputs and at most `7 · 2 ^ winCard` gates — an enormous constant, exactly as the paper's `lem:pack-check-size`, and formally harmless. `chk_isCheckCircuit` is the hypothesis of `lem:correct-tableau`; `Gc` is its gate count. * `eOf T σ = 5 (⌈log T⌉ + ⌈log σ⌉) + 24` is the exponent of the tableau length: under the validity…
--
--   **Definitions** (4): `MIPRE.TM.CookLevin.Desc.Gc` (The number of gates of the check circuit.); `MIPRE.TM.CookLevin.Desc.chk` (**The check circuit of the interpreter machine**: a truth-table circuit of `chkFun`, taken from `Fml.exists_circuit`.); `MIPRE.TM.CookLevin.Desc.chkFun` (The local check predicate of the interpreter machine as a Boolean function of the window bits, in the canonical order.); `MIPRE.TM.CookLevin.Desc.eOf` (The exponent of the tableau length: `5 (⌈log T⌉ + ⌈log σ⌉) + 24`.).
--
--   **Formalization Note** The bundle is the module `MIPRE.TM.CookLevin.Params` (`MIPRE/TM/CookLevin/Params.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 50 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/Params.lean

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/Params.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds
import Definitions.hex_17.hex_56.Def_MIPRE_TM_CookLevin_Families
import Definitions.hex_e7.hex_e7.Def_MIPRE_TM_CookLevin_Window
import Definitions.hex_3f.hex_59.Def_MIPRE_TM_CookLevin_FamilyFml
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr
import Definitions.hex_6a.hex_ba.Def_MIPRE_TM_Interp_CopyTree
import Definitions.hex_c5.hex_55.Def_MIPRE_TM_Interp_GetEnv
import Definitions.hex_64.hex_6d.Def_MIPRE_TM_Interp_Desc
import Definitions.hex_15.hex_83.Def_MIPRE_TM_Interp_Step
import Definitions.hex_fd.hex_a2.Def_MIPRE_TM_Interp_InputRoutines
import Definitions.hex_b4.hex_e3.Def_MIPRE_TM_Interp_Run
import Definitions.hex_03.hex_61.Def_MIPRE_Foundations_SAT_Table
import Theorems.hex_3c.hex_25.Thm_MIPRE_SAT_Fml_exists_circuit

/-!
# The parameters of the describer: the check circuit and the tableau length

Two constants and one choice.

* `chk` is the check circuit of the interpreter machine: the truth-table circuit
  (`Fml.table`) of its local check predicate `checkPred U 1`, of `winCard 7 6 Sym Ctl` inputs
  and at most `7 · 2 ^ winCard` gates — an enormous constant, exactly as the paper's
  `lem:pack-check-size`, and formally harmless. `chk_isCheckCircuit` is the hypothesis of
  `lem:correct-tableau`; `Gc` is its gate count.
* `eOf T σ = 5 (⌈log T⌉ + ⌈log σ⌉) + 24` is the exponent of the tableau length: under the
  validity hypotheses and `|a|, |b| ≤ T`, the accepting run of `U` is shorter than
  `2 ^ eOf T σ` (`runBound_le_two_pow`), so the tableau of `Sof (eOf T σ)` steps is long
  enough. The bound comes from an explicit fifth-power majorant of `runBound`
  (`runBound_le`) (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

/-! ## The check circuit -/

open Classical in
/-- The local check predicate of the interpreter machine as a Boolean function of the window
bits, in the canonical order. -/
noncomputable def chkFun (x : Fin (winCard 7 6 Sym Ctl) → Bool) : Bool :=
  decide (checkPred U Sym.one fun wv => x (Fintype.equivFin _ wv))

/-- **The check circuit of the interpreter machine**: a truth-table circuit of `chkFun`,
taken from `Fml.exists_circuit`. It is never unfolded: its defining term mentions
`Fintype.card (WinVar 7 6 Sym Ctl)`, whose evaluation does not terminate in practice. -/
noncomputable def chk : Circuit := (Fml.exists_circuit (winCard 7 6 Sym Ctl) chkFun).choose

/-- The number of gates of the check circuit. -/
noncomputable def Gc : ℕ := chk.gates.length

/-! ## The tableau length -/

section RunBound

variable (D : Prog) (n T Q σ : ℕ) (x y a b : BitStr)

end RunBound

/-- The exponent of the tableau length: `5 (⌈log T⌉ + ⌈log σ⌉) + 24`. -/
def eOf (T σ : ℕ) : ℕ := 5 * Nat.size T + 5 * Nat.size σ + 24

end MIPRE.TM.CookLevin.Desc


