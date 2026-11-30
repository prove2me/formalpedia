-- Prove2me | Definitions.hex_bf.hex_9e.Def_MIPRE_Foundations_Introspection_FieldPolynomialProg
-- name    : MIPRE_Foundations_Introspection_FieldPolynomialProg
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T05:31:56.143397+00:00
-- url     : https://prove2.me/theorems/bf9e27a3-c5fd-4f61-98c0-7fda6bfce11f
-- title:
--   Definitions of FieldPolynomialProg: Uniform evaluation of field coefficient vectors Coefficients are listed in increasing degree order
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.FieldPolynomialProg` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Uniform evaluation of field coefficient vectors. Coefficients are listed in increasing degree order. The program constructs the field modulus once, then uses Horner's rule. Its ambient polynomial bound also holds on malformed inputs: every step preserves the modulus and evaluation point, and the accumulator's bit length can only decrease. This file does not parse answers or claim correctness of the Pauli decider. It supplies the arithmetic operation needed by its two line tests.
--
--   **Definitions** (5): `MIPRE.Introspection.FieldPolynomialProgram.evalCoeffs` (Evaluation of a coefficient list in increasing degree order.); `MIPRE.Introspection.FieldPolynomialProgram.hornerFoldProg` (Horner evaluation with an explicit modulus, point and initial accumulator.); `MIPRE.Introspection.FieldPolynomialProgram.shoupHornerProg` (One ambient program, uniform in both field width and coefficient count.); `_private.MIPRE.Foundations.Introspection.FieldPolynomialProg.0.MIPRE.Introspection.FieldPolynomialProgram.hornerStep`; `_private.MIPRE.Foundations.Introspection.FieldPolynomialProg.0.MIPRE.Introspection.FieldPolynomialProgram.hornerStepProg`.
--
--   **Embedded lemmas** (6): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `evalCoeffs_cons`, `evalCoeffs_nil`, `fold_hornerStep`, `fold_hornerStep_acc`, `hornerStep_bounded`, `hornerStep_width`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.FieldPolynomialProg` (`MIPRE/Foundations/Introspection/FieldPolynomialProg.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 89 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/FieldPolynomialProg.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/FieldPolynomialProg.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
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
import Definitions.hex_c8.hex_52.Def_MIPRE_Foundations_LowDegree_BinaryPower
import Definitions.hex_ad.hex_fc.Def_MIPRE_Foundations_LowDegree_BinaryQuotient
import Definitions.hex_c0.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryNormalize
import Definitions.hex_8f.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryDivision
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
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_18.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_45.hex_c6.Def_MIPRE_Foundations_LowDegree_BinaryGroupAlgebra
import Definitions.hex_03.hex_a4.Def_MIPRE_Foundations_LowDegree_FiniteReducedComponents
import Definitions.hex_fa.hex_aa.Def_MIPRE_Foundations_LowDegree_IdempotentSplit
import Definitions.hex_a8.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComponents
import Definitions.hex_0a.hex_ab.Def_MIPRE_Foundations_LowDegree_BinaryComponentsProg
import Definitions.hex_9a.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFrobenius
import Definitions.hex_c6.hex_58.Def_MIPRE_Foundations_LowDegree_BinaryQuotientComponents
import Definitions.hex_ff.hex_e9.Def_MIPRE_Foundations_LowDegree_BinaryQuotientFactors
import Definitions.hex_52.hex_09.Def_MIPRE_Foundations_LowDegree_BinaryGCD
import Definitions.hex_f6.hex_c0.Def_MIPRE_Foundations_LowDegree_BinaryFactorization
import Definitions.hex_97.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCyclotomicSeed
import Definitions.hex_80.hex_fe.Def_MIPRE_Foundations_LowDegree_BinarySubstitution
import Definitions.hex_ca.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueLoop
import Definitions.hex_09.hex_ff.Def_MIPRE_Foundations_LowDegree_BinaryNonresidueCorrectness
import Definitions.hex_16.hex_7c.Def_MIPRE_Foundations_LowDegree_BinaryQuotientOrbit
import Definitions.hex_85.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryTraceBits
import Definitions.hex_2a.hex_69.Def_MIPRE_Foundations_LowDegree_BinaryOrbitPolynomial
import Definitions.hex_31.hex_51.Def_MIPRE_Foundations_LowDegree_BinaryOrbitDescent
import Definitions.hex_47.hex_03.Def_MIPRE_Foundations_LowDegree_BinaryQuotientPolynomial
import Definitions.hex_5e.hex_fd.Def_MIPRE_Foundations_LowDegree_BinaryQuotientTranslation
import Definitions.hex_2e.hex_4b.Def_MIPRE_Foundations_LowDegree_BinaryCoprimeDegree
import Definitions.hex_0c.hex_54.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumPolynomial
import Definitions.hex_0b.hex_c7.Def_MIPRE_Foundations_LowDegree_BinaryComposedSumProg
import Definitions.hex_de.hex_72.Def_MIPRE_Foundations_LowDegree_BinaryOddPrimeProgram
import Definitions.hex_70.hex_8f.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerTrace
import Definitions.hex_a7.hex_62.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreier
import Definitions.hex_fc.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierProg
import Definitions.hex_c2.hex_6b.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierTower
import Definitions.hex_e1.hex_f5.Def_MIPRE_Foundations_LowDegree_BinaryArtinSchreierLoop
import Definitions.hex_be.hex_8b.Def_MIPRE_Foundations_LowDegree_UnaryDegreeArithmetic
import Definitions.hex_63.hex_94.Def_MIPRE_Foundations_LowDegree_UnaryPrimality
import Definitions.hex_74.hex_87.Def_MIPRE_Foundations_LowDegree_UnaryPrimePower
import Definitions.hex_29.hex_0d.Def_MIPRE_Foundations_LowDegree_BinaryDegreeFactors
import Definitions.hex_4b.hex_86.Def_MIPRE_Foundations_LowDegree_BinaryDegreeDecomposition
import Definitions.hex_59.hex_ec.Def_MIPRE_Foundations_LowDegree_BinaryPrimePowerDispatch
import Definitions.hex_2f.hex_ed.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleAssembly
import Definitions.hex_77.hex_71.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleConstructor
import Definitions.hex_76.hex_19.Def_MIPRE_Foundations_LowDegree_Shoup
import Definitions.hex_2c.hex_76.Def_MIPRE_Foundations_LowDegree_ShoupCoefficients
import Definitions.hex_2a.hex_90.Def_MIPRE_Foundations_SAT_QuotientField
import Definitions.hex_d6.hex_c0.Def_MIPRE_Foundations_SAT_FieldTrace
import Definitions.hex_08.hex_8a.Def_MIPRE_Foundations_SAT_FieldCoordinates
import Definitions.hex_1b.hex_5d.Def_MIPRE_Foundations_LowDegree_BinaryFold
import Definitions.hex_ba.hex_09.Def_MIPRE_Foundations_SAT_NormalElementProg
import Theorems.hex_92.hex_3d.Thm_MIPRE_LowDegree_BinaryPolynomial_length_mulReduce_le

/-! # Uniform evaluation of field coefficient vectors

Coefficients are listed in increasing degree order. The program constructs the
field modulus once, then uses Horner's rule. Its ambient polynomial bound also
holds on malformed inputs: every step preserves the modulus and evaluation
point, and the accumulator's bit length can only decrease.

This file does not parse answers or claim correctness of the Pauli decider.
It supplies the arithmetic operation needed by its two line tests.
-/

noncomputable section
namespace MIPRE.Introspection.FieldPolynomialProgram
open Cost Cost.PolyTimeFun Polynomial LowDegree.BinaryPolynomial SAT

/-- Evaluation of a coefficient list in increasing degree order. -/
def evalCoeffs {R : Type*} [Semiring R] (x : R) (coeffs : List R) : R :=
  coeffs.foldr (fun c a => a * x + c) 0

@[simp] theorem evalCoeffs_nil {R : Type*} [Semiring R] (x : R) :
    evalCoeffs x [] = 0 := rfl

@[simp] theorem evalCoeffs_cons {R : Type*} [Semiring R] (x c : R) (coeffs : List R) :
    evalCoeffs x (c :: coeffs) = evalCoeffs x coeffs * x + c := rfl

def hornerStep (s : BitStr × BitStr × BitStr) (c : BitStr) :
    BitStr × BitStr × BitStr :=
  (s.1, s.2.1, xorBits (mulReduce s.1 s.2.2 s.2.1) c)

theorem hornerStep_width (s : BitStr × BitStr × BitStr) (c : BitStr) :
    (hornerStep s c).2.2.length ≤ s.2.2.length := by
  change (xorBits (mulReduce s.1 s.2.2 s.2.1) c).length ≤ _
  rw [length_xorBits]
  exact (min_le_left _ _).trans (length_mulReduce_le _ _ _)

theorem fold_hornerStep (l : List BitStr) (s : BitStr × BitStr × BitStr) :
    (l.foldl hornerStep s).1 = s.1 ∧
    (l.foldl hornerStep s).2.1 = s.2.1 ∧
    (l.foldl hornerStep s).2.2.length ≤ s.2.2.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, le_rfl⟩
  | cons c l ih =>
    obtain ⟨hp, hx, ha⟩ := ih (hornerStep s c)
    exact ⟨hp, hx, ha.trans (hornerStep_width s c)⟩

theorem fold_hornerStep_acc (l : List BitStr) (p x a : BitStr) :
    (l.foldl hornerStep (p, x, a)).2.2 =
      l.foldl (fun a c => xorBits (mulReduce p a x) c) a := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => exact ih _

def hornerStepProg :
    PolyTimeFun ((BitStr × BitStr × BitStr) × BitStr) (BitStr × BitStr × BitStr) :=
  let p := fst.comp fst
  let x := fst.comp (snd.comp fst)
  let a := snd.comp (snd.comp fst)
  p.pair (x.pair (xorBitsProg.comp
    ((mulReduceProg.comp (p.pair (a.pair x))).pair snd)))

theorem hornerStep_bounded : FoldBounded hornerStepProg (5 * X + 5) := by
  intro l s pre post _
  change esize (pre.foldl hornerStep s) ≤ _
  obtain ⟨hp, hx, ha⟩ := fold_hornerStep pre s
  have hi := length_le_esize_list s.2.2
  have ho := esize_bitStr_le (pre.foldl hornerStep s).2.2
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  change esize (pre.foldl hornerStep s).1 +
    (esize (pre.foldl hornerStep s).2.1 + esize (pre.foldl hornerStep s).2.2 + 1) + 1 ≤ _
  rw [hp, hx]
  simp only [esize_prod, hs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- Horner evaluation with an explicit modulus, point and initial accumulator.
The initial accumulator is useful for the correctness induction; ordinary
polynomial evaluation initializes it to the field's zero vector. -/
def hornerFoldProg :
    PolyTimeFun (List BitStr × (BitStr × BitStr × BitStr)) BitStr :=
  congr (((snd.comp snd).comp
      (foldl hornerStepProg (5 * X + 5) hornerStep_bounded)).comp
      ((PolyTimeFun.reverse.comp fst).pair snd))
    (fun z => z.1.foldr (fun c a => xorBits (mulReduce z.2.1 a z.2.2.1) c) z.2.2.2)
    (by
      rintro ⟨l, p, x, a⟩
      change (l.reverse.foldl hornerStep (p, x, a)).2.2 = _
      rw [fold_hornerStep_acc]
      exact List.foldr_eq_foldl_reverse.symm)

/-- One ambient program, uniform in both field width and coefficient count. -/
def shoupHornerProg : PolyTimeFun (Unary × BitStr × List BitStr) BitStr :=
  hornerFoldProg.comp ((snd.comp snd).pair
    ((shoupLowerCoeffs.comp fst).pair
      ((fst.comp snd).pair (shoupZeroProg.comp fst))))

end MIPRE.Introspection.FieldPolynomialProgram
end


