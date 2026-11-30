-- Prove2me | Definitions.hex_2f.hex_ed.Def_MIPRE_Foundations_LowDegree_BinaryIrreducibleAssembly
-- name    : MIPRE_Foundations_LowDegree_BinaryIrreducibleAssembly
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T03:17:31.722459+00:00
-- url     : https://prove2.me/theorems/2fed37c8-c29b-4269-8c5e-c44fbda4d510
-- title:
--   Definitions of BinaryIrreducibleAssembly: A globally bounded assembly of coprime prime-power irreducibles
-- statement:
--   The definitions of the module `MIPRE.Foundations.LowDegree.BinaryIrreducibleAssembly` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # A globally bounded assembly of coprime prime-power irreducibles
--
--   **Definitions** (5): `MIPRE.LowDegree.BinaryPolynomial.AssemblyState` (The unary target-degree cap and the current monic lower coefficients.); `MIPRE.LowDegree.BinaryPolynomial.assembleBitsProg` (One uniform program assembles the supplied polynomial list with a global width cap.); `MIPRE.LowDegree.BinaryPolynomial.assemblyStep` (Every step clips its new modulus to the original unary target-degree cap.); `MIPRE.LowDegree.BinaryPolynomial.composedLowerBits` (Lower coefficients of the normalized composed-sum polynomial.); `_private.MIPRE.Foundations.LowDegree.BinaryIrreducibleAssembly.0.MIPRE.LowDegree.BinaryPolynomial.assemblyStepProg`.
--
--   **Embedded lemmas** (4): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `fold_assemblyStep_shape`, `assemblyStepProg_apply`, `assemblyStep_bounded`, `degree_prod_pos`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.LowDegree.BinaryIrreducibleAssembly` (`MIPRE/Foundations/LowDegree/BinaryIrreducibleAssembly.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 68 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/LowDegree/BinaryIrreducibleAssembly.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/LowDegree/BinaryIrreducibleAssembly.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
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

/-! # A globally bounded assembly of coprime prime-power irreducibles -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial BinaryQuotient DegreeArithmetic

/-- Lower coefficients of the normalized composed-sum polynomial. -/
def composedLowerBits (p g : BitStr) : BitStr :=
  (normalizeBits (composedSumBits p g)).dropLast

/-- The unary target-degree cap and the current monic lower coefficients. -/
abbrev AssemblyState := Unary × BitStr

/-- Every step clips its new modulus to the original unary target-degree cap. -/
def assemblyStep (s : AssemblyState) (g : BitStr) : AssemblyState :=
  (s.1, (composedLowerBits s.2 g).take s.1.length)

/-- No raw fold state can exceed its initial width or the supplied cap. -/
theorem fold_assemblyStep_shape (l : List BitStr) (s : AssemblyState) :
    (l.foldl assemblyStep s).1 = s.1 ∧
    (l.foldl assemblyStep s).2.length ≤ max s.2.length s.1.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_max_left _ _⟩
  | cons g l ih =>
    have h := ih (assemblyStep s g)
    refine ⟨h.1, h.2.trans ?_⟩
    change max ((composedLowerBits s.2 g).take s.1.length).length s.1.length ≤ _
    exact max_le ((List.length_take_le _ _).trans (le_max_right _ _)) (le_max_right _ _)

theorem degree_prod_pos (l : List BitStr)
    (h : ∀ g ∈ l, Irreducible (polyOfBits g)) :
    0 < (l.map (fun g => (polyOfBits g).natDegree)).prod := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h g (by simp)).natDegree_pos (ih (fun a ha => h a (by simp [ha])))

def assemblyStepProg : PolyTimeFun (AssemblyState × BitStr) AssemblyState :=
  let cap := fst.comp fst
  let p := snd.comp fst
  cap.pair (take.comp ((dropLastBitsProg.comp (normalizeBitsProg.comp
    (composedSumBitsProg.comp (p.pair snd)))).pair cap))

theorem assemblyStepProg_apply (s : AssemblyState) (g : BitStr) :
    assemblyStepProg (s, g) = assemblyStep s g := by
  simp only [assemblyStepProg, comp_apply, pair_apply, fst_apply, snd_apply, take_apply,
    dropLastBitsProg_apply, normalizeBitsProg_apply, composedSumBitsProg_apply]
  rfl

theorem assemblyStep_bounded : FoldBounded assemblyStepProg (5 * X + 5) := by
  intro l s pre post _
  have hstep : assemblyStepProg.step = assemblyStep := by
    funext a g
    exact assemblyStepProg_apply a g
  change esize (pre.foldl assemblyStepProg.step s) ≤ _
  rw [hstep]
  obtain ⟨hu, hp⟩ := fold_assemblyStep_shape pre s
  have he := esize_bitStr_le (pre.foldl assemblyStep s).2
  have hp0 := length_le_esize_bitStr s.2
  have hu0 := length_le_esize_list s.1
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hu]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- One uniform program assembles the supplied polynomial list with a global width cap. -/
def assembleBitsProg : PolyTimeFun (List BitStr × Unary × BitStr) BitStr :=
  snd.comp (foldl assemblyStepProg (5 * X + 5) assemblyStep_bounded)

end MIPRE.LowDegree.BinaryPolynomial

end


