-- Prove2me | solution 1 for MIPRE.Introspection.isometricPOVM_map_mats_eq
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T03:04:59.628652+00:00
-- url     : https://prove2.me/submissions/c7597144-8f9b-4103-9ba2-5b2790bb3ed7

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/IsometricCompletionError.lean (solution of MIPRE.Introspection.isometricPOVM_map_mats_eq);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability
import Definitions.hex_54.hex_63.Def_MIPRE_Foundations_Introspection_IsometricStrategy

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {H R A : Type*} [Fintype H] [DecidableEq H]
  [Fintype R] [DecidableEq R] [Fintype A]
theorem isometricPOVM_mats (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) (a : A) :
    ((isometricPOVM V hV a₀ M hM).mats a).val =
      isometricEffect V a₀ (fun a => (M.mats a).val) a := rfl
end
end MIPRE.Introspection

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection
open Matrix Finset Classical
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {H R A B : Type*} [Fintype H] [DecidableEq H]
  [Fintype R] [DecidableEq R] [Fintype A] [Fintype B]
theorem _root_.solution (V : Matrix R H ℂ) (hV : Vᴴ * V = 1)
    (a₀ : A) (M : POVM A H) (hM : IsPVM (fun a => (M.mats a).val)) (f : A → B) (b : B) :
    (((isometricPOVM V hV a₀ M hM).map f).mats b).val =
      isometricEffect V (f a₀) (fun b => ((M.map f).mats b).val) b := by
  rw [POVM.map_mats]
  simp only [isometricPOVM_mats, isometricEffect, sum_add_distrib]
  have hs : (∑ a ∈ univ.filter (fun a => f a = b), isometricImage V (M.mats a).val) =
      isometricImage V ((M.map f).mats b).val := by
    rw [POVM.map_mats]
    simp only [isometricImage, Matrix.mul_sum, Matrix.sum_mul]
  rw [hs]
  congr 1
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and]
  by_cases h : f a₀ = b
  · subst b
    simp
  · simp [h, Ne.symm h]
end MIPRE.Introspection
