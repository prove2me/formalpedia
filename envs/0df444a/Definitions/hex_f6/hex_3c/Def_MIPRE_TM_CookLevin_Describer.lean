-- Prove2me | Definitions.hex_f6.hex_3c.Def_MIPRE_TM_CookLevin_Describer
-- name    : MIPRE_TM_CookLevin_Describer
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T01:58:02.996307+00:00
-- url     : https://prove2.me/theorems/f63cf6d3-35a1-4b33-9775-1c039803cbc6
-- title:
--   Definitions of Describer: The describer circuit and the clauses it describes `descCirc e T D n x y` is the circuit of the describer: the…
-- statement:
--   The definitions of the module `MIPRE.TM.CookLevin.Describer` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The describer circuit and the clauses it describes. `descCirc e T D n x y` is the circuit of the describer: the flattening of the formula `tableauPlusF` on the candidate that reads the three `m`-bit indices and the three signs off its `3m + 3` inputs (`candOf`). `mem_formula3_iff` is what it describes: a clause of `Fin (2 ^ m)` is accepted iff its three indices decode to the literals of a clause of `tableauPlus` — the tableau of `U` on the input tapes `fixedOf` together with the two answer-end clauses (`planning/succinct-cook-levin.md`, S3).
--
--   **Definitions** (7): `MIPRE.TM.CookLevin.Desc.FixedLen` (The tapes are short enough for the tableau.); `MIPRE.TM.CookLevin.Desc.candOf` (The candidate the describer reads off its inputs: the three `m`-bit indices at bases `0`, `m`, `2m` and the three signs at `3m`, `3m + 1`,…); `MIPRE.TM.CookLevin.Desc.candOfClause` (The candidate of a clause: the fields of its three indices and its three signs.); `MIPRE.TM.CookLevin.Desc.descCirc` (**The describer circuit**: the flattening of `descFml` on `3 m + 3` inputs.); `MIPRE.TM.CookLevin.Desc.descFml` (The formula of the describer.); `MIPRE.TM.CookLevin.Desc.fixedOf` (The input tapes of the interpreter machine: the program, the index, the time bound in unary and the two questions are fixed; the two answer…); `MIPRE.TM.CookLevin.Desc.tabsOf` (The value formulas of the fixed tapes.).
--
--   **Formalization Note** The bundle is the module `MIPRE.TM.CookLevin.Describer` (`MIPRE/TM/CookLevin/Describer.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 53 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/TM/CookLevin/Describer.lean

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/Describer.lean (definition bundle: declarations the uploaded statements rest on);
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
import Mathlib.Data.Nat.Bitwise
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
import Definitions.hex_85.hex_ba.Def_MIPRE_TM_CookLevin_Params
import Definitions.hex_e5.hex_53.Def_MIPRE_TM_CookLevin_AnsEnd
import Definitions.hex_6f.hex_50.Def_MIPRE_TM_CookLevin_Index

/-!
# The describer circuit and the clauses it describes

`descCirc e T D n x y` is the circuit of the describer: the flattening of the formula
`tableauPlusF` on the candidate that reads the three `m`-bit indices and the three signs off
its `3m + 3` inputs (`candOf`). `mem_formula3_iff` is what it describes: a clause of
`Fin (2 ^ m)` is accepted iff its three indices decode to the literals of a clause of
`tableauPlus` — the tableau of `U` on the input tapes `fixedOf` together with the two
answer-end clauses (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## Reading the input bits of a clause -/

/-! ## The input tapes -/

/-- The input tapes of the interpreter machine: the program, the index, the time bound in
unary and the two questions are fixed; the two answer tapes are free. -/
def fixedOf (D : Prog) (n T : ℕ) (x y : BitStr) : Fin 7 → Option (List Sym) :=
  ![some (S D.toData), some (S (encode n)), some (List.replicate T .one), some (S (encode x)),
    some (S (encode y)), none, none]

/-- The tapes are short enough for the tableau. -/
def FixedLen (e : ℕ) (D : Prog) (n T : ℕ) (x y : BitStr) : Prop :=
  ∀ (j : Fin 7) (s : List Sym), fixedOf D n T x y j = some s → s.length ≤ Sof e

/-- The value formulas of the fixed tapes. -/
noncomputable def tabsOf (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) (A : FieldsF) :
    List (ℕ × Fml) :=
  [(0, cellValF e A (codesOf (S D.toData))), (1, cellValF e A (codesOf (S (encode n)))),
    (2, unaryValF e T A), (3, cellValF e A (codesOf (S (encode x)))),
    (4, cellValF e A (codesOf (S (encode y))))]

/-! ## The candidate of formulas -/

/-- The candidate the describer reads off its inputs: the three `m`-bit indices at bases `0`,
`m`, `2m` and the three signs at `3m`, `3m + 1`, `3m + 2`. -/
noncomputable def candOf (e G T : ℕ) : CandF :=
  ⟨litFields e G T 0, inp (3 * mOf e G), litFields e G T (mOf e G), inp (3 * mOf e G + 1),
    litFields e G T (2 * mOf e G), inp (3 * mOf e G + 2)⟩

/-! ## The circuit -/

/-- The formula of the describer. -/
noncomputable def descFml (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  tableauPlusF e Gc T (tabsOf e T D n x y (litFields e Gc T 0)) [5, 6] (tplsOf Gc chk)
    (candOf e Gc T)

/-- **The describer circuit**: the flattening of `descFml` on `3 m + 3` inputs. -/
noncomputable def descCirc (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Circuit :=
  (descFml e T D n x y).toCircuit (3 * mOf e Gc + 3)

/-! ## What the circuit describes -/

/-- The candidate of a clause: the fields of its three indices and its three signs. -/
noncomputable def candOfClause (e T : ℕ) (c : Clause3 (Fin (2 ^ mOf e Gc))) : Cand :=
  ⟨fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₁.var), c.l₁.pos,
    fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₂.var), c.l₂.pos,
    fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₃.var), c.l₃.pos⟩

section Eval

variable (e T : ℕ) (c : Clause3 (Fin (2 ^ mOf e Gc)))

end Eval

end MIPRE.TM.CookLevin.Desc


