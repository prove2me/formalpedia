-- Prove2me | Definitions.hex_a4.hex_94.Def_MIPRE_Foundations_Introspection_DecisionPreparationCost
-- name    : MIPRE_Foundations_Introspection_DecisionPreparationCost
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T04:52:34.169029+00:00
-- url     : https://prove2.me/theorems/a4944c5c-b10f-423a-8a10-c9a6ade2d043
-- title:
--   Definitions of DecisionPreparationCost: Uniform costs for one shared introspection resource preparation
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.DecisionPreparationCost` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # Uniform costs for one shared introspection resource preparation
--
--   **Definitions** (12): `MIPRE.Introspection.DecisionPreparation.appendPoly` (Cost of appending a result, with input and subroutine costs bounded by fixed polynomials of the same resource parameter.); `MIPRE.Introspection.DecisionPreparation.boundsMajorant`; `MIPRE.Introspection.DecisionPreparation.boundsPoly`; `MIPRE.Introspection.DecisionPreparation.clockPoly`; `MIPRE.Introspection.DecisionPreparation.compiledPoly`; `MIPRE.Introspection.DecisionPreparation.firstPoly`; `MIPRE.Introspection.DecisionPreparation.fourthPoly`; `MIPRE.Introspection.DecisionPreparation.kernelPoly`; `MIPRE.Introspection.DecisionPreparation.pauliPoly`; `MIPRE.Introspection.DecisionPreparation.preparationPoly`; `MIPRE.Introspection.DecisionPreparation.secondPoly`; `MIPRE.Introspection.DecisionPreparation.thirdPoly`.
--
--   **Embedded lemmas** (1): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `boundsMajorant_polyBounded`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.DecisionPreparationCost` (`MIPRE/Foundations/Introspection/DecisionPreparationCost.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 83 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/DecisionPreparationCost.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/DecisionPreparationCost.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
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
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_6b.hex_a9.Def_MIPRE_Foundations_CL_DetypingClock
import Definitions.hex_2c.hex_01.Def_MIPRE_Foundations_Pipeline_Introspection
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_aa.hex_28.Def_MIPRE_Foundations_Introspection_ClockArithmetic
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
import Definitions.hex_e7.hex_9c.Def_MIPRE_Foundations_Introspection_SourceCompilerParams
import Definitions.hex_8f.hex_ad.Def_MIPRE_Foundations_Introspection_PauliSamplerParams
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_ff.hex_bc.Def_MIPRE_Foundations_Introspection_ClockCompiler
import Definitions.hex_67.hex_12.Def_MIPRE_Foundations_Introspection_ClockSimulationCost
import Definitions.hex_c4.hex_64.Def_MIPRE_Foundations_Introspection_SourceCompilerParamsCost
import Definitions.hex_b6.hex_ae.Def_MIPRE_Foundations_Introspection_PauliSamplerParamsCost
import Definitions.hex_d4.hex_d4.Def_MIPRE_Foundations_Introspection_SourceCompilerGuard
import Definitions.hex_ee.hex_65.Def_MIPRE_Foundations_Introspection_ParserGuard
import Definitions.hex_b4.hex_28.Def_MIPRE_Foundations_Introspection_SourceCompiler
import Definitions.hex_30.hex_54.Def_MIPRE_Foundations_Introspection_SourceCompilerCost
import Definitions.hex_d0.hex_85.Def_MIPRE_Foundations_Introspection_DecisionPreparation
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_ac.hex_6c.Thm_MIPRE_Introspection_PauliSamplerParameters_costMajorant_polyBounded

/-! # Uniform costs for one shared introspection resource preparation -/

noncomputable section
namespace MIPRE.Introspection.DecisionPreparation
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program SourceCompiler Polynomial

def boundsMajorant (c v : ℕ) : ℕ :=
  let h := PauliSamplerParameters.widthBound c v
  2 * PauliSamplerParameters.unaryMajorant v + 2 * (4*v+1) + 4*v+20 +
    ClockArithmetic.mulCost v v + (parameterSeed c).timeBound.eval (2*v+1) +
    (14*h+9 + (exponentBitsCost h + PauliSamplerParameters.unaryMajorant h+1) +
      parameterPost.timeBound.eval (6*h+5)+12) +
    (16*h+13 + exponentBitsCost h + boundsPost.timeBound.eval (8*h+9)+12)+4

theorem boundsMajorant_polyBounded (c : ℕ) : PolyBounded (boundsMajorant c) := by
  unfold boundsMajorant PauliSamplerParameters.widthBound PauliSamplerParameters.unaryMajorant
    ClockArithmetic.mulCost exponentBitsCost
  repeat' first
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.eval
    | apply PolyBounded.const
    | exact PolyBounded.id

/-- Cost of appending a result, with input and subroutine costs bounded by
fixed polynomials of the same resource parameter. -/
def appendPoly (arg : PolyTimeFun Data Data) (p q : Polynomial ℕ) : Polynomial ℕ :=
  (appendRoute arg).timeBound.comp p + 3 * arg.timeBound.comp p + 3 * p + q + q +
    treePair.timeBound.comp (p+q+1) + 18

def clockPoly : Polynomial ℕ := ClockArithmetic.clockCostPoly 5
def pauliPoly (c : ℕ) : Polynomial ℕ := (PauliSamplerParameters.costMajorant_polyBounded c).poly
def boundsPoly (c : ℕ) : Polynomial ℕ := (boundsMajorant_polyBounded c).poly
def firstPoly : Polynomial ℕ := appendPoly parameterInput X clockPoly
def secondPoly : Polynomial ℕ := firstPoly +
  appendPoly (inputRaw.comp treeHead) firstPoly ClockSimulation.reindexCostPoly + 1
def thirdPoly (c : ℕ) : Polynomial ℕ := secondPoly +
  appendPoly (parameterInput.comp (treeHead.comp treeHead)) secondPoly (pauliPoly c) + 1
def fourthPoly (c : ℕ) : Polynomial ℕ := thirdPoly c +
  appendPoly (parameterInput.comp (treeHead.comp (treeHead.comp treeHead)))
    (thirdPoly c) (boundsPoly c) + 1
def preparationPoly (c : ℕ) : Polynomial ℕ := fourthPoly c + finish.timeBound.comp (fourthPoly c) + 1

def kernelPoly (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : Polynomial ℕ :=
  preparationPoly c + kernel.timeBound.comp (preparationPoly c) + 1

def compiledPoly (c : ℕ) (kernel : PolyTimeFun KernelInput Bool) : Polynomial ℕ :=
  kernelPoly c kernel + X + 2

end MIPRE.Introspection.DecisionPreparation


