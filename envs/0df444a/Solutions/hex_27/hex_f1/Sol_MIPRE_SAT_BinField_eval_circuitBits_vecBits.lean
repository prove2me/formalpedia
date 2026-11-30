-- Prove2me | solution 1 for MIPRE.SAT.BinField.eval_circuitBits_vecBits
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T02:48:49.971516+00:00
-- url     : https://prove2.me/submissions/a2365404-e57d-4d70-b582-4d75e0029cc5

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/SAT/FieldVectors.lean (solution of MIPRE.SAT.BinField.eval_circuitBits_vecBits);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_05.hex_cd.Def_MIPRE_Foundations_SAT_GateProg
import Definitions.hex_28.hex_11.Def_MIPRE_Foundations_SAT_InputRouting
import Definitions.hex_c1.hex_a7.Def_MIPRE_Foundations_SAT_InputRoutingProg
import Definitions.hex_22.hex_44.Def_MIPRE_Foundations_SAT_CircuitArithmetization
import Definitions.hex_0b.hex_e9.Def_MIPRE_Foundations_SAT_GateFieldEval
import Definitions.hex_e7.hex_06.Def_MIPRE_Foundations_SAT_CircuitFieldEval
import Definitions.hex_b8.hex_03.Def_MIPRE_Foundations_LowDegree_FiniteVariables
import Definitions.hex_5f.hex_64.Def_MIPRE_Foundations_SAT_FiniteCircuitArithmetization
import Definitions.hex_b5.hex_9d.Def_MIPRE_Foundations_SAT_CircuitFieldCorrect
import Definitions.hex_8b.hex_1a.Def_MIPRE_Foundations_SAT_FieldVectors
import Theorems.hex_28.hex_c0.Thm_MIPRE_SAT_Circuit_evalBits_circuitBits_finite

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
attribute [instance] MIPRE.SAT.BinField.instField MIPRE.SAT.BinField.instFintype MIPRE.SAT.BinField.instDecidableEq

namespace MIPRE.SAT.BinField
noncomputable section
open Cost LowDegree MvPolynomial
variable {k : ℕ} (E : BinField k)
attribute [instance] MIPRE.SAT.BinField.instField MIPRE.SAT.BinField.instFintype MIPRE.SAT.BinField.instDecidableEq
theorem width_vecBits {n : ℕ} (v : Fin n → E.carrier) {b : Cost.BitStr} (hb : b ∈ E.vecBits v) :
    b.length = k := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
  exact E.length_toBits a
end
end MIPRE.SAT.BinField

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.SAT.BinField
open Cost LowDegree LowDegree.BinaryPolynomial
variable {k : ℕ} (E : BinField k)
theorem _root_.solution (C : Circuit) (hC : C.WellFormed)
    (p : BitStr) (hp : p ≠ []) (hpk : p.length = k)
    [CharP E.carrier 2] (root : E.carrier)
    (hroot : root ^ p.length = BinaryPolynomial.evalBits root p)
    (hencode : ∀ a : E.carrier, BinaryPolynomial.evalBits root (E.toBits a) = a)
    (v : Fin (C.inputs + C.size) → E.carrier) :
    BinaryPolynomial.evalBits root (Circuit.circuitBits p
      ((E.vecBits v).take C.inputs) ((E.vecBits v).drop C.inputs) C.gates) =
      MvPolynomial.eval v C.finiteArith := by
  let x := (E.vecBits v).take C.inputs
  let w := (E.vecBits v).drop C.inputs
  have hxlen : x.length = C.inputs := by simp [x]
  have hwlen : w.length = C.size := by simp [w]
  have hx : ∀ b ∈ x, b.length = p.length := by
    intro b hb
    exact (E.width_vecBits v (List.mem_of_mem_take hb)).trans hpk.symm
  have hw : ∀ b ∈ w, b.length = p.length := by
    intro b hb
    exact (E.width_vecBits v (List.mem_of_mem_drop hb)).trans hpk.symm
  rw [Circuit.evalBits_circuitBits_finite C hC root p hp hroot x w hxlen hwlen hx hw]
  congr 2
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.addCases_left]
    have hg : x.getD a [] = E.toBits (v (Fin.castAdd C.size a)) := by
      simp only [x, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt a.isLt]
      exact getD_vecBits E v (Fin.castAdd C.size a)
    rw [hg, hencode]
  · simp only [Fin.addCases_right]
    have hg : w.getD b [] = E.toBits (v (Fin.natAdd C.inputs b)) := by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_drop]
      exact getD_vecBits E v (Fin.natAdd C.inputs b)
    rw [hg, hencode]
end MIPRE.SAT.BinField
