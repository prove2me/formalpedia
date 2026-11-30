-- Prove2me | Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
-- name    : StdSimplexMeasure_Integral_Slicing
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:31:00.148903+00:00
-- url     : https://prove2.me/theorems/ce65b3f1-6053-4121-bf8e-4dc9866769c8
-- title:
--   Slicing
-- statement:
--   Definitions and structural lemmas for Slicing, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
@[expose] section
noncomputable section StdSimplexIntegral
namespace MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
def stdSimplexDoubleComplementEquiv (i j : ι) (hij : i ≠ j) :
    {q : {q : ι // q ≠ i} // q ≠ ⟨j, hij.symm⟩} ≃
      {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩} where
  toFun q := ⟨⟨q.val.val, fun h => q.property (Subtype.ext h)⟩,
    fun h => q.val.property (congrArg Subtype.val h)⟩
  invFun q := ⟨⟨q.val.val, fun h => q.property (Subtype.ext h)⟩,
    fun h => q.val.property (congrArg Subtype.val h)⟩
  left_inv q := by ext; rfl
  right_inv q := by ext; rfl
end MeasureTheory
end StdSimplexIntegral


