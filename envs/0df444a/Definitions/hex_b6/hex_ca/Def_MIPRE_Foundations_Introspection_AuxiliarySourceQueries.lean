-- Prove2me | Definitions.hex_b6.hex_ca.Def_MIPRE_Foundations_Introspection_AuxiliarySourceQueries
-- name    : MIPRE_Foundations_Introspection_AuxiliarySourceQueries
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:48:22.413871+00:00
-- url     : https://prove2.me/theorems/b6ca6840-0172-4c1a-8670-449b38583daa
-- title:
--   Definitions of AuxiliarySourceQueries: Executable source queries and matrix reconstruction The clock is supplied once as unary data
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.AuxiliarySourceQueries` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Executable source queries and matrix reconstruction. The clock is supplied once as unary data. Matrix reconstruction queries the linear map on the standard basis and transposes those columns. All operations are polynomial in the explicit clock, source text, and register length. Correctness is used only after the prefix scan establishes the source interface's attained-prefix premise.
--
--   **Definitions** (11): `MIPRE.Introspection.AuxiliarySource.Context`; `MIPRE.Introspection.AuxiliarySource.budget`; `MIPRE.Introspection.AuxiliarySource.factor`; `MIPRE.Introspection.AuxiliarySource.index`; `MIPRE.Introspection.AuxiliarySource.inputPrefix`; `MIPRE.Introspection.AuxiliarySource.level`; `MIPRE.Introspection.AuxiliarySource.linear` (Read a returned bit string; malformed results also terminate.); `MIPRE.Introspection.AuxiliarySource.player`; `MIPRE.Introspection.AuxiliarySource.query`; `MIPRE.Introspection.AuxiliarySource.queryInput`; `MIPRE.Introspection.AuxiliarySource.source`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.AuxiliarySourceQueries` (`MIPRE/Foundations/Introspection/AuxiliarySourceQueries.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 39 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/AuxiliarySourceQueries.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/AuxiliarySourceQueries.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_f0.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryLinear
import Definitions.hex_e9.hex_28.Def_MIPRE_Foundations_LowDegree_BinaryElimination
import Definitions.hex_da.hex_b5.Def_MIPRE_Foundations_LowDegree_BinaryBasisProg
import Definitions.hex_45.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryEchelon
import Definitions.hex_44.hex_c2.Def_MIPRE_Foundations_LowDegree_BinaryEchelon_B
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_c6.hex_ba.Def_MIPRE_Foundations_LowDegree_BinarySolve_B
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_d3.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve_B
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_79.hex_5e.Def_MIPRE_Foundations_Introspection_ClockedQueryProgram
import Theorems.hex_e2.hex_ef.Thm_MIPRE_CL_Detyping_Program_readBits_encode

/-! # Executable source queries and matrix reconstruction

The clock is supplied once as unary data. Matrix reconstruction queries the
linear map on the standard basis and transposes those columns. All operations
are polynomial in the explicit clock, source text, and register length.
Correctness is used only after the prefix scan establishes the source
interface's attained-prefix premise.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliarySource
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear

abbrev Context := Unary × Prog × ℕ × Bool × ℕ × BitStr

def budget : PolyTimeFun Context Unary := fst
def source : PolyTimeFun Context Prog := fst.comp snd
def index : PolyTimeFun Context ℕ := fst.comp (snd.comp snd)
def player : PolyTimeFun Context Bool := fst.comp (snd.comp (snd.comp snd))
def level : PolyTimeFun Context ℕ := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def inputPrefix : PolyTimeFun Context BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def queryInput (kind : ℕ) : PolyTimeFun (BitStr × Context) Data :=
  encoded.comp ((index.comp snd).pair ((const kind).pair ((player.comp snd).pair
    ((level.comp snd).pair ((inputPrefix.comp snd).pair fst)))))

def query (U : ClockedUniversalMachine) (kind : ℕ) : PolyTimeFun (BitStr × Context) Data :=
  (ClockedQuery.run U).comp ((budget.comp snd).pair ((source.comp snd).pair (queryInput kind)))

/-- Read a returned bit string; malformed results also terminate. -/
def linear (U : ClockedUniversalMachine) : PolyTimeFun (BitStr × Context) BitStr :=
  readBits.comp (treeTail.comp (query U 2))

def factor (U : ClockedUniversalMachine) : PolyTimeFun Context BitStr :=
  (readBits.comp (treeTail.comp (query U 3))).comp ((const []).pair (PolyTimeFun.id _))

end MIPRE.Introspection.AuxiliarySource
end


