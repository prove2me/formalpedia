-- Prove2me | Definitions.hex_c5.hex_3b.Def_MIPRE_Foundations_Pipeline_PowDomRun
-- name    : MIPRE_Foundations_Pipeline_PowDomRun
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:27:37.475232+00:00
-- url     : https://prove2.me/theorems/c53b4001-4eaa-4847-91af-2f6343b23c58
-- title:
--   Definitions of PowDomRun: Runs within a powered monomial `PRuns W X K c m e p x r`: the program `p` runs from `x` to `r` at a cost below `(c (W +…
-- statement:
--   The definitions of the module `MIPRE.Foundations.Pipeline.PowDomRun` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Runs within a powered monomial. `PRuns W X K c m e p x r`: the program `p` runs from `x` to `r` at a cost below `(c (W + 1)^m X^e)^{K + 1}` (`MIPRE.Pipeline.PDom`). The combinators follow the program constructors the pipeline's routines are built from — a polynomial-time function's code (`ptf`), sequencing (`seq`), a stage keeping a context (`stage`), hardcoding (`hardcode`), the universal machine (`univ`), and the two unary loops (`toUnary`, `pow`) — and each returns its constants from those of its arguments, so that a chain of them has constants uniform in `W`, `X`, `K` and the data. The…
--
--   **Definitions** (3): `MIPRE.Pipeline.PRuns` (`p` runs from `x` to `r` at a cost below `(c (W + 1)^m X^e)^{K + 1}`.); `MIPRE.Pipeline.powInit` (The initialization of `powProg`.); `MIPRE.Pipeline.toUnaryInit` (The initialization of `toUnaryProg`.).
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Pipeline.PowDomRun` (`MIPRE/Foundations/Pipeline/PowDomRun.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 51 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Pipeline/PowDomRun.lean; blueprint lem:ar-construction

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Pipeline/PowDomRun.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_be.hex_8b.Def_MIPRE_Foundations_LowDegree_UnaryDegreeArithmetic
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_fb.hex_6d.Def_MIPRE_Foundations_Repeat_Dom
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_d0.hex_42.Def_MIPRE_Foundations_Cost_While
import Definitions.hex_8d.hex_80.Def_MIPRE_Foundations_Pipeline_UnaryArith
import Definitions.hex_56.hex_65.Def_MIPRE_Foundations_Pipeline_PowDom
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time

/-!
# Runs within a powered monomial

`PRuns W X K c m e p x r`: the program `p` runs from `x` to `r` at a cost below
`(c (W + 1)^m X^e)^{K + 1}` (`MIPRE.Pipeline.PDom`). The combinators follow the program
constructors the pipeline's routines are built from — a polynomial-time function's code
(`ptf`), sequencing (`seq`), a stage keeping a context (`stage`), hardcoding (`hardcode`), the
universal machine (`univ`), and the two unary loops (`toUnary`, `pow`) — and each returns its
constants from those of its arguments, so that a chain of them has constants uniform in `W`, `X`,
`K` and the data.

The explicit running times of the unary loops are `toUnaryProg_time` and `powProg_time`: they are
polynomial in the *values* involved.
-/

namespace MIPRE.Pipeline

open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.DegreeArithmetic

/-! ## The unary loops -/

/-- The initialization of `toUnaryProg`. -/
noncomputable abbrev toUnaryInit : PolyTimeFun Data Data :=
  encoded.comp ((readNat).pair (const ([] : Unary)))

/-- The initialization of `powProg`. -/
noncomputable abbrev powInit : PolyTimeFun Data Data :=
  encoded.comp ((readNat.comp treeTail).pair ((const (unary 1)).pair (readUnary.comp treeHead)))

/-! ## Sizes -/

/-! ## Runs within a powered monomial -/

/-- `p` runs from `x` to `r` at a cost below `(c (W + 1)^m X^e)^{K + 1}`. -/
def PRuns (W X K c m e : ℕ) (p : Prog) (x r : Data) : Prop :=
  ∃ t, PDom W X K c m e t ∧ p.Runs x r t

namespace PRuns

variable {W X K : ℕ}

end PRuns

end MIPRE.Pipeline


