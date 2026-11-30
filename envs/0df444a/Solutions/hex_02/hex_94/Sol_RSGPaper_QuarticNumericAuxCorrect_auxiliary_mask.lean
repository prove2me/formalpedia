-- Prove2me | solution 1 for RSGPaper.QuarticNumericAuxCorrect.auxiliary_mask
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:27:27.62552+00:00
-- url     : https://prove2.me/submissions/ea0d0119-2a79-4e2e-b2e4-78b0574cd276

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Data.Finset.Prod

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide

@[simp] theorem fromBool_false : fromBool false = 0 := rfl

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
open EIGSiteChecks
open EIGLinearSystem (toBool_add)

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

theorem xorFold_bits (xs : List Bool) (start : Bool) :
    xs.foldl (fun x y => x ^^ y) start = toBool (fromBool start + (xs.map fromBool).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih]
    have l : fromBool (start ^^ b) = fromBool start + fromBool b := by
      apply toBool_injective
      simp [toBool_add]
    rw [l, List.map_cons, List.sum_cons, add_assoc]

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open EIGRawCoefficients (xorSum xorFold_bits)
open OAI.MetricKMedian.Binary.Automatic

theorem ofFn_map_range {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← EIGNumericRuntime.finRange_vals, List.map_map, List.finRange, List.map_ofFn]
  rfl

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem affine (f : A → Bit)
    (vanishes : ∀ x y, QuarticJointGuards.delta x (QuarticJointGuards.delta y f) 0 = 0) (x : A) :
    f x = f 0+linearPart f vanishes x := by
  change f x = f 0+(f x+f 0)
  rw [add_comm (f x) (f 0),QuarticCayley.cancel_twice]

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticBinaryField

/-! The word algorithms and quotient arithmetic are adapted from
`GapCVP.Core.EffectiveBinaryField` and `GapCVP.BinaryFieldInverseAlgebra`. -/

open scoped BigOperators
open Polynomial

end RSGPaper.QuarticBinaryField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

attribute [local semireducible] index

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem index_is_effective (side : ℕ) : index side = QuarticFiniteIndex.dataIndex side := rfl



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticAuxSlope

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticDataTensor
open QuarticCoreHyperplane

variable {side : ℕ}

theorem read_slope (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) (x : Data side) :
    measured p u ℓ x = measured p u ℓ 0+slope p u ℓ annihilates x :=
  QuarticAffineDifference.affine (measured p u ℓ) _ x

end RSGPaper.QuarticAuxSlope

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticCompilerSizes

open RSGRecognition
open EIGNumericRuntime
open QuarticSATWidth
open QuarticPaddingPipeline
open QuarticChannelLayout
open QuarticGraphSize
open QuarticCanonicalProfiles
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem cap_eq (fuel : Word) {k : ℕ} (enough : k ≤ fuel.length) : cap fuel k = 2^k := by
  rw [cap,powerOfTwo_value,List.length_take,Nat.min_eq_left enough]

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericField

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

def pack {d : ℕ} (x : QuarticBinaryField.Word d) : ℕ := EIGBinaryAddress.number d x

def unpack (d x : ℕ) : QuarticBinaryField.Word d := fun i => x.testBit i.val

theorem read_pack {d : ℕ} (x : QuarticBinaryField.Word d) : unpack d (pack x) = x :=
  funext fun i => number_testBit _ x i

theorem power_eq (w : Width) {i : ℕ} (small : i ≤ w.length) : power w i = 2^i := by
  rw [power,powerOfTwo_value,List.length_take,Nat.min_eq_left small]

theorem pack_list {n : ℕ} (x : QuarticBinaryField.Word n) :
    OAI.MetricKMedian.Binary.Word.value (List.ofFn x) = pack x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,OAI.MetricKMedian.Binary.Word.value_cons,ih]; rfl

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [← finRange_vals,List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

theorem bits_correct (w : Width) (a : ℕ) : bits w a = List.ofFn (unpack w.length a) :=
  index_map w.length a.testBit

private theorem fold_xor (xs : List Bool) (s : Bool) :
    xs.foldl (fun a b => a ^^ b) s = (s ^^ xorSum xs) := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    have step : xorSum (x::xs) = (x ^^ xorSum xs) := by
      unfold xorSum at *
      rw [List.foldl_cons]
      simpa only [Bool.false_xor] using ih x
    rw [step]
    cases s <;> cases x <;> cases xorSum xs <;> rfl

theorem multiplyBit_correct (w : Width) (a b : ℕ) (k : Fin (2*w.length)) :
    multiplyBit w a b k.val = QuarticBinaryField.multiplyWords (unpack w.length a) (unpack w.length b) k := by
  unfold multiplyBit QuarticBinaryField.multiplyWords
  rw [indices,← finRange_vals,List.map_map]
  have inner (i : Fin w.length) (init : Bool) :
      (List.finRange w.length).foldl
          (fun acc j => if i.val+j.val=k.val then acc ^^ (a.testBit i.val && b.testBit j.val) else acc) init =
        (init ^^ xorSum ((indices w).map
          (fun j => decide (i.val+j=k.val) && a.testBit i.val && b.testBit j))) := by
    rw [← fold_xor,indices,← finRange_vals,List.map_map,List.foldl_map]
    congr 1
    funext acc j
    dsimp
    by_cases hit : i.val+j.val=k.val <;> simp [hit]
  rw [xorSum,List.foldl_map]
  congr 1
  funext init i
  simpa only [indices,← finRange_vals,Function.comp_def,unpack] using (inner i init).symm

theorem product_correct (w : Width) (a b : ℕ) :
    product w a b = pack (QuarticBinaryField.multiplyWords (unpack w.length a) (unpack w.length b)) := by
  unfold product indices doubleWidth
  rw [List.length_append,← two_mul,index_map]
  simp only [multiplyBit_correct,pack_list]

attribute [local irreducible] product monic

theorem monic_correct (w : Width) (p : QuarticBinaryField.Word w.length) (positive : 0 < w.length) :
    monic w (pack p) = pack (QuarticBinaryField.monicWord p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [monic,powerOfTwo_value,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases lower : i < w.length
  · have below : i < 2*w.length := by omega
    have read := number_testBit (2*w.length) (QuarticBinaryField.monicWord p) ⟨i,below⟩
    have coefficient := number_testBit w.length p ⟨i,lower⟩
    change (pack (QuarticBinaryField.monicWord p)).testBit i = _ at read
    change (pack p).testBit i = _ at coefficient
    rw [read,coefficient]
    have different : i ≠ w.length := by omega
    simp [QuarticBinaryField.monicWord,lower,different,Ne.symm different]
  · have vanish := Nat.testBit_lt_two_pow
      ((EIGBinaryAddress.number_lt w.length p).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt lower)))
    change (pack p).testBit i = false at vanish
    rw [vanish]
    by_cases below : i < 2*w.length
    · have read := number_testBit (2*w.length) (QuarticBinaryField.monicWord p) ⟨i,below⟩
      change (pack (QuarticBinaryField.monicWord p)).testBit i = _ at read
      rw [read]
      simp [QuarticBinaryField.monicWord,lower,eq_comm]
    · have top := Nat.testBit_lt_two_pow
        ((EIGBinaryAddress.number_lt (2*w.length) (QuarticBinaryField.monicWord p)).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt below)))
      change (pack (QuarticBinaryField.monicWord p)).testBit i = false at top
      rw [top]
      have different : i ≠ w.length := by omega
      simp [different,Ne.symm different]

private theorem range_doubled (n : ℕ) :
    (List.range n).flatMap (fun i => [2*i,1+2*i]) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    have size : 2*(n+1) = 2*n+1+1 := by omega
    rw [size,List.range_succ,List.range_succ,List.append_assoc]
    simp [Nat.add_comm]

theorem allWords_codes (d : ℕ) :
    (QuarticBinaryField.allWords d).map pack = List.range (2^d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [QuarticBinaryField.allWords,List.map_flatMap]
    have pair (p : QuarticBinaryField.Word d) :
        ([Fin.cases false p,Fin.cases true p].map pack) = [2*pack p,1+2*pack p] := by
      simp only [List.map_cons,List.map_nil,pack,EIGBinaryAddress.number,Fin.cases_zero,Fin.cases_succ]
      simp [Bool.toNat]
    simp only [pair]
    calc
      _ = ((QuarticBinaryField.allWords d).map pack).flatMap (fun i => [2*i,1+2*i]) :=
        (List.flatMap_map pack (fun i => [2*i,1+2*i]) (QuarticBinaryField.allWords d)).symm
      _ = _ := by rw [ih,range_doubled,pow_succ,Nat.mul_comm]

theorem noFactors_correct (w : Width) (p : QuarticBinaryField.Word w.length) (positive : 0 < w.length) :
    noFactors w (List.range (2^w.length)) (pack p) = QuarticBinaryField.noProperFactors w.length p := by
  rw [← allWords_codes]
  unfold noFactors QuarticBinaryField.noProperFactors
  simp only [List.all_map,Function.comp_def]
  congr 1
  funext a
  congr 1
  funext b
  rw [product_correct,read_pack,read_pack,monic_correct _ _ positive]
  have injective := EIGBinaryAddress.number_injective (2*w.length)
  by_cases same : QuarticBinaryField.multiplyWords a b = QuarticBinaryField.monicWord p
  · simp [same]
  · have unequal : pack (QuarticBinaryField.multiplyWords a b) ≠ pack (QuarticBinaryField.monicWord p) :=
      fun eq => same (injective eq)
    simp [same,unequal]

theorem modulus_correct (fuel : Word) (w : Width) (positive : 0 < w.length) (room : 2^w.length ≤ fuel.length) :
    modulus fuel w = pack (QuarticBinaryField.irreducibleWord w.length) := by
  have candidates : candidateCodes fuel w = List.range (2^w.length) := by
    unfold candidateCodes
    rw [powerOfTwo_value,boundedRange_eq fuel room]
  have tests (p : QuarticBinaryField.Word w.length) :
      noFactors w (candidateCodes fuel w) (pack p) = QuarticBinaryField.noProperFactors w.length p := by
    rw [candidates,noFactors_correct _ _ positive]
  have ordered : candidateCodes fuel w = (QuarticBinaryField.allWords w.length).map pack :=
    candidates.trans (allWords_codes _).symm
  have found :
      (candidateCodes fuel w).find? (noFactors w (candidateCodes fuel w)) =
        (QuarticBinaryField.findIrreducibleWord? w.length).map pack := by
    calc
      _ = ((QuarticBinaryField.allWords w.length).map pack).find? (noFactors w (candidateCodes fuel w)) :=
        congrArg (List.find? (noFactors w (candidateCodes fuel w))) ordered
      _ = _ := by
        rw [List.find?_map]
        simp only [Function.comp_def,tests,QuarticBinaryField.findIrreducibleWord?]
  obtain ⟨p,chosen,_⟩ := QuarticBinaryField.findIrreducibleWord?_exists w.length positive
  rw [chosen,Option.map_some] at found
  let i := (candidateCodes fuel w).findIdx (noFactors w (candidateCodes fuel w))
  have at_i : (candidateCodes fuel w)[i]? = some (pack p) := by
    rw [← List.find?_eq_getElem?_findIdx]
    exact found
  have below : i < (candidateCodes fuel w).length := List.getElem?_eq_some_iff.mp at_i |>.choose
  have small : i < 2^w.length := by simpa [candidates] using below
  rw [candidates,List.getElem?_range small] at at_i
  have index : i = pack p := Option.some.inj at_i
  change (if i < (candidateCodes fuel w).length then i else 0) = _
  rw [if_pos below,index,QuarticBinaryField.irreducibleWord,chosen]
  rfl

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericReduction

open RSGRecognition
open QuarticNumericField
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem toggle_ofFn {n : ℕ} (w : QuarticBinaryField.Word n) (i : ℕ) (bit : Bool) :
    toggle (List.ofFn w) i bit = List.ofFn (fun k : Fin n => if k.val=i then w k ^^ bit else w k) := by
  unfold toggle indices
  rw [List.length_ofFn,index_map]
  congr 1
  funext k
  simp [read,k.isLt]

theorem toggle_correct {n : ℕ} (w : QuarticBinaryField.Word n) (i : Fin n) (bit : Bool) :
    toggle (List.ofFn w) i.val bit = List.ofFn (QuarticBinaryField.xorAt w i bit) := by
  rw [toggle_ofFn]
  congr 1
  funext k
  simp [QuarticBinaryField.xorAt,Fin.val_inj]

theorem toggle_outside {n : ℕ} (w : QuarticBinaryField.Word n) (i : ℕ) (bit : Bool) (outside : n ≤ i) :
    toggle (List.ofFn w) i bit = List.ofFn w := by
  rw [toggle_ofFn]
  congr 1
  funext k
  have different : k.val ≠ i := by have := k.isLt; omega
  exact if_neg different

private theorem shift_fold (w : Width) (lower degree : ℕ)
    (rows : List (Fin w.length)) (data : QuarticBinaryField.Word (2*w.length)) :
    toggleAll (List.ofFn data)
        (rows.map fun i => (degree-w.length+i.val,lower.testBit i.val)) =
      List.ofFn (rows.foldl (fun acc i =>
        if within : degree-w.length+i.val < 2*w.length then
          QuarticBinaryField.xorAt acc ⟨degree-w.length+i.val,within⟩ (lower.testBit i.val)
        else acc) data) := by
  induction rows generalizing data with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons,toggleAll,List.foldl_cons]
    by_cases within : degree-w.length+i.val < 2*w.length
    · rw [dif_pos within]
      have changeBit := toggle_correct data ⟨degree-w.length+i.val,within⟩ (lower.testBit i.val)
      change toggleAll (toggle (List.ofFn data) (degree-w.length+i.val) (lower.testBit i.val))
        (rows.map _) = _
      rw [changeBit]
      exact ih _
    · rw [dif_neg within]
      change toggleAll (toggle (List.ofFn data) (degree-w.length+i.val) (lower.testBit i.val))
        (rows.map _) = _
      rw [toggle_outside _ _ _ (Nat.le_of_not_gt within)]
      exact ih _

private theorem shift_correct (w : Width) (lower i : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    toggleAll (List.ofFn data) (shiftSteps w lower i) =
      List.ofFn (QuarticBinaryField.shiftXor (unpack w.length lower) i data) := by
  unfold shiftSteps indices QuarticBinaryField.shiftXor
  rw [← finRange_vals,List.map_map]
  exact shift_fold w lower i _ data

theorem pass_correct (w : Width) (lower degree : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    pass (List.ofFn data) (w,lower,degree) =
      List.ofFn (QuarticBinaryField.reduceAt (unpack w.length lower) degree data) := by
  unfold pass QuarticBinaryField.reduceAt
  dsimp only
  rw [List.length_ofFn]
  by_cases bounds : w.length ≤ degree ∧ degree < 2*w.length
  · rw [dif_pos bounds]
    have readBit : read (List.ofFn data) degree = data ⟨degree,bounds.2⟩ := by simp [read,bounds.2]
    rw [readBit]
    simp only [bounds.1,bounds.2,decide_true,Bool.true_and]
    split
    · rw [toggle_correct data ⟨degree,bounds.2⟩]
      exact shift_correct w lower degree _
    · rfl
  · rw [dif_neg bounds]
    rcases not_and_or.mp bounds with tooLow | tooHigh
    · simp [tooLow]
    · simp [tooHigh]

theorem reduce_correct (w : Width) (lower : ℕ) (data : QuarticBinaryField.Word (2*w.length)) :
    reduce w lower (List.ofFn data) = List.ofFn (QuarticBinaryField.reduceProduct (unpack w.length lower) data) := by
  unfold reduce reductionSteps indices QuarticBinaryField.reduceProduct
  rw [List.foldl_map]
  generalize (List.range w.length) = offsets
  induction offsets generalizing data with
  | nil => rfl
  | cons i offsets ih =>
    simp only [List.foldl_cons]
    rw [pass_correct]
    exact ih _

theorem multiplyMod_correct (w : Width) (lower a b : ℕ) :
    multiplyMod w lower a b = pack (QuarticBinaryField.multiplyMod (unpack w.length lower)
      (unpack w.length a) (unpack w.length b)) := by
  unfold multiplyMod
  have recorded (f : QuarticBinaryField.Word (2*w.length)) :
      bits (doubleWidth w) (pack f) = List.ofFn f := by
    rw [bits_correct]
    apply List.ext_getElem
    · simp [doubleWidth,two_mul]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,unpack]
      exact EIGNumericBits.number_testBit _ f ⟨i,by simpa only [List.length_ofFn] using h₂⟩
  have cut (f : QuarticBinaryField.Word (2*w.length)) :
      (List.ofFn f).take w.length = List.ofFn (QuarticBinaryField.truncateWord f) := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn,Nat.min_eq_left (by omega : w.length ≤ 2*w.length)]
    · intro i h₁ h₂
      simp only [List.getElem_take,List.getElem_ofFn,QuarticBinaryField.truncateWord]
  simp only [product_correct,recorded,reduce_correct,cut,pack_list]
  rfl

end RSGPaper.QuarticNumericReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericFieldOps

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticNumericField
open QuarticNumericReduction
open OAI.MetricKMedian.Binary.Automatic

theorem unitCode (w : Width) (i : Fin w.length) : power w i.val = pack (QuarticBinaryField.unitWord i) := by
  rw [power_eq w i.isLt.le]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow]
  by_cases bound : j < w.length
  · have read := number_testBit w.length (QuarticBinaryField.unitWord i) ⟨j,bound⟩
    change (pack (QuarticBinaryField.unitWord i)).testBit j = _ at read
    rw [read]
    simp [QuarticBinaryField.unitWord,eq_comm,Fin.ext_iff]
  · have size : pack (QuarticBinaryField.unitWord i) < 2^j :=
      (EIGBinaryAddress.number_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt bound))
    rw [Nat.testBit_lt_two_pow size]
    have distinct : i.val ≠ j := by have := i.isLt; omega
    simp [distinct]

theorem field_product (w : Width) (a b : QuarticBinaryField.Word w.length) :
    multiplyMod w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) (pack b) =
      pack (QuarticBinaryField.wordProduct a b) := by
  rw [multiplyMod_correct,read_pack,read_pack,read_pack]
  rfl

theorem trace_correct (w : Width) (a : QuarticBinaryField.Word w.length) :
    trace w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) =
      EIGSiteChecks.toBool (QuarticBinaryField.traceWord a) := by
  unfold trace indices xorSum QuarticBinaryField.traceWord
  rw [xorFold_bits,EIGSiteChecks.fromBool_false,zero_add,index_map,List.map_ofFn,List.sum_ofFn]
  apply congrArg EIGSiteChecks.toBool
  apply Finset.sum_congr rfl
  intro i _
  have bit := number_testBit w.length
    (QuarticBinaryField.multiplyMod (QuarticBinaryField.irreducibleWord w.length) a (QuarticBinaryField.unitWord i)) i
  change (pack _).testBit i.val = _ at bit
  simp only [Function.comp_def]
  rw [unitCode,field_product]
  unfold QuarticBinaryField.wordProduct
  rw [bit]
  rfl

end RSGPaper.QuarticNumericFieldOps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericLayout

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticChannelLayout
open BooleanMonomials
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericDataCorrect

open QuarticNumericData
open QuarticChannelLayout
open QuarticFiniteIndex

theorem index_core {side : ℕ} (g : Group) (i : Fin (side+1)) :
    (dataIndex side (.inl (g,i))).val = core side g.val i.val := by
  change i.val+(side+1)*g.val = g.val*(side+1)+i.val
  ring

theorem index_selector {side : ℕ} (p : Pair) :
    (dataIndex side (QuarticChannelLayout.selector p)).val = QuarticNumericData.selector side (pairIndex p).val := by
  change 4*(side+1)+(pairIndex p).val = _
  rfl

theorem index_aux {side : ℕ} (p : Pair) (b : Bool) (i : Fin (side+1)) :
    (dataIndex side (auxiliary p b i)).val = aux side (pairIndex p).val b.toNat i.val := by
  cases b
  · change 4*(side+1)+(6+(i.val+(side+1)*0+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring
  · change 4*(side+1)+(6+(i.val+(side+1)*1+2*(side+1)*(pairIndex p).val)) = _
    unfold aux
    simp [Bool.toNat] <;> ring

theorem first_read (p : Pair) : firstGroup (pairIndex p).val = p.val.1.val := by revert p; decide

theorem second_read (p : Pair) : secondGroup (pairIndex p).val = p.val.2.val := by revert p; decide

private theorem core_small {side : ℕ} (g : Group) (i : Fin (side+1)) : core side g.val i.val < 4*(side+1) := by
  have lower : g.val+1 ≤ 4 := g.isLt
  have upper := Nat.mul_le_mul_right (side+1) lower
  rw [Nat.add_mul,one_mul] at upper
  unfold core
  omega

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open BooleanMonomials

theorem core_address (s : ℕ) (d : DataIndex s) :
    QuarticCoreProjection.hasCore d = true ↔ (dataIndex s d).val < 4*(s+1) := by
  rcases d with ⟨g,i⟩|p|⟨p,b,i⟩
  · rw [index_core]
    exact ⟨fun _ => core_small g i,fun _ => rfl⟩
  · change false = true ↔ (dataIndex s (QuarticChannelLayout.selector p)).val < _
    rw [index_selector]
    simp [QuarticNumericData.selector]
  · change false = true ↔ (dataIndex s (auxiliary p b i)).val < _
    rw [index_aux]
    simp [aux] <;> omega

end RSGPaper.QuarticNumericDataCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticNumericCoordinates

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open ChartNumericInput
open EIGRawCoefficients
open EIGSiteChecks

theorem codeBit {n : ℕ} (v : Pos n) (i : Fin n) :
    (vectorCode v).testBit i.val = toBool (v i) := EIGNumericBits.number_testBit n (fun j => toBool (v j)) i

theorem codeBit_out {n : ℕ} (v : Pos n) {k : ℕ} (outside : n ≤ k) :
    (vectorCode v).testBit k = false :=
  Nat.testBit_lt_two_pow ((vectorCode_lt v).trans_le (Nat.pow_le_pow_right (by decide) outside))

theorem shiftBit (fuel : Word) {start : ℕ} (fit : start ≤ fuel.length) (x k : ℕ) :
    (splice fuel start 0 x).testBit k = (if k < start then false else x.testBit (k-start)) := by
  rw [splice,cap_eq _ fit,Nat.testBit_two_pow_mul_add _ (by positivity : 0 < (2:ℕ)^start)]
  simp

theorem xorRange {n : ℕ} (bits : ℕ → Bool) (terms : Fin n → Bit)
    (point : ∀ i : Fin n, fromBool (bits i.val) = terms i) :
    xorSum ((List.range n).map bits) = toBool (∑ i, terms i) := by
  unfold xorSum
  rw [xorFold_bits,fromBool_false,zero_add,MatrixBits.ofFn_map_range,List.map_ofFn,List.sum_ofFn]
  exact congrArg toBool (Finset.sum_congr rfl (fun i _ => point i))

theorem dot_correct (w : Word) {n : ℕ} (size : w.length=n) (v z : Pos n) :
    QuarticNumericPalette.dot w (vectorCode v) (vectorCode z) = toBool (∑ i, v i*z i) := by
  unfold QuarticNumericPalette.dot
  rw [size]
  apply xorRange
  intro i
  rw [codeBit,codeBit,← toBool_and,fromBool_toBool]

end RSGPaper.QuarticNumericCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericNativeCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticChannelLayout
open QuarticCompilerSizes
open QuarticCanonicalProfiles

theorem native_fit (x : Config) (room : Room x) : firstWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ room
  unfold posWidth positionWidth
  omega

theorem data_fit (x : Config) (room : Room x) : dataWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ (native_fit x room)
  unfold firstWidth nativeWidth fieldWidth
  omega

theorem unit_exact (x : Config) {n : ℕ} (fit : n ≤ x.1.length) (i : Fin n) :
    unit x i.val = vectorCode (EIGLinearSystem.basis i) := by
  rw [unit,cap_eq _ (i.isLt.le.trans fit)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow]
  by_cases inside : k < n
  · rw [show (vectorCode (EIGLinearSystem.basis i)).testBit k =
      EIGSiteChecks.toBool (EIGLinearSystem.basis i ⟨k,inside⟩) from codeBit _ ⟨k,inside⟩]
    by_cases eq : i.val=k
    · have same : i = (⟨k,inside⟩ : Fin n) := Fin.ext eq
      subst i
      simp [EIGLinearSystem.basis,EIGSiteChecks.toBool]
    · have ne : (⟨k,inside⟩ : Fin n) ≠ i := fun same => eq (congrArg Fin.val same.symm)
      simp [eq,EIGLinearSystem.basis,Pi.single_eq_of_ne ne,EIGSiteChecks.toBool]
  · have eq : i.val ≠ k := fun e => inside (e ▸ i.isLt)
    rw [decide_eq_false eq,codeBit_out _ (Nat.le_of_not_gt inside)]

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericEnumerations

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open EIGSiteChecks
open QuarticNumericLocalRows
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericDirections
open QuarticNumericData
open QuarticCompilerSizes
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticVertexNumbers
open QuarticEffectiveLinearForms

theorem data_axes (x : Config) (room : Room x) :
    QuarticNumericLocalRows.dataIndices x = (List.finRange (dataWidth x.2.1)).map Fin.val := by
  rw [finRange_vals]
  unfold QuarticNumericLocalRows.dataIndices widthTokens coreWidth
  rw [List.length_take,Nat.min_eq_left (data_fit x room)]

end RSGPaper.QuarticNumericEnumerations

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericCouplers
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericDataCorrect
open QuarticNumericEnumerations
open QuarticLiteralDirection (Data)
open QuarticCoreProjection

theorem aux_at (s : ℕ) (p : Data s) (i : Fin (dataWidth s)) :
    QuarticCoreProjection.auxPart s p i = if i.val < 4*(s+1) then 0 else p i := by
  let d := (QuarticFiniteIndex.dataIndex s).symm i
  have idx : QuarticSliceCoefficients.index s d = i := by
    rw [QuarticSliceCoefficients.index_is_effective]
    exact (QuarticFiniteIndex.dataIndex s).apply_symm_apply i
  have core := corePart_read p d
  rw [idx] at core
  have test := core_address s d
  have addr : (QuarticFiniteIndex.dataIndex s d).val=i.val := by
    rw [← QuarticSliceCoefficients.index_is_effective,idx]
  rw [addr] at test
  change p i + corePart s p i = _
  rw [core]
  by_cases h : i.val < 4*(s+1)
  · rw [if_pos h,if_pos (test.mpr h),QuarticCayley.double]
  · have f : hasCore d = false := Bool.eq_false_iff.mpr (fun p => h (test.mp p))
    rw [if_neg h,f]
    exact add_zero _

theorem aux_part_exact (x : Config) (room : Room x) (p : Data x.2.1) :
    QuarticNumericCouplers.auxPart x (vectorCode p) = vectorCode (QuarticCoreProjection.auxPart x.2.1 p) := by
  let n := 4*(x.2.1+1)
  have enough : n ≤ x.1.length := by
    have fit := data_fit x room
    unfold n dataWidth at *
    omega
  unfold QuarticNumericCouplers.auxPart
  rw [cap_eq _ enough]
  have div := Nat.mod_add_div (vectorCode p) (2^n)
  have cleared : vectorCode p-vectorCode p%2^n = splice x.1 n 0 (vectorCode p / 2^n) := by
    rw [splice,cap_eq _ enough,add_zero]
    omega
  change vectorCode p-vectorCode p%2^n = _
  rw [cleared]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [shiftBit x.1 enough]
  by_cases fit : k < dataWidth x.2.1
  · let i : Fin (dataWidth x.2.1) := ⟨k,fit⟩
    have read := codeBit (QuarticCoreProjection.auxPart x.2.1 p) i
    rw [aux_at] at read
    change (if k<n then false else (vectorCode p / 2^n).testBit (k-n)) = _ 
    change (vectorCode (QuarticCoreProjection.auxPart x.2.1 p)).testBit k =
      EIGSiteChecks.toBool (if k<n then 0 else p i) at read
    rw [read]
    by_cases low : k < n
    · rw [if_pos low,if_pos low]
      rfl
    · rw [if_neg low,if_neg low,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt low)]
      exact codeBit p i
  · rw [codeBit_out _ (Nat.le_of_not_gt fit)]
    by_cases low : k < n
    · rw [if_pos low]
    · rw [if_neg low,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt low)]
      exact codeBit_out p (Nat.le_of_not_gt fit)

theorem data_fuel_width (x : Config) (room : Room x) :
    (dataFuel x).length=dataWidth x.2.1 := by
  unfold dataFuel QuarticNumericData.widthTokens QuarticNumericData.coreWidth
  rw [List.length_take,Nat.min_eq_left (data_fit x room)]

theorem data_dot (x : Config) (room : Room x) (p q : Data x.2.1) :
    dataDot x (vectorCode p) (vectorCode q) = EIGSiteChecks.toBool (CubicGauge.dot p q) :=
  dot_correct _ (data_fuel_width x room) p q

end RSGPaper.QuarticNumericAuxCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericModelCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericModel
open QuarticNumericDataCorrect
open QuarticNumericField
open QuarticNumericCoordinates
open QuarticSliceLayout
open QuarticChannelLayout
open QuarticFiniteIndex
open QuarticComplementPairs
open QuarticBinaryField
open EIGRawCoefficients (xorSum xorFold_bits)

theorem contains_exact (xs : List ℕ) (i : ℕ) : QuarticNumericModel.contains xs i = true ↔ i ∈ xs := by
  simp [QuarticNumericModel.contains,ColorRemovalNumeric.absent,List.all_eq_true]

private theorem opposite_index (p : Pair) : (pairIndex (opposite p)).val = 5-(pairIndex p).val := by
  revert p
  decide

def termCode {side : ℕ} (t : SliceTerm side) : FieldTerm :=
  ((pairIndex t.allocation).val,t.squared.toNat,t.aux.val,t.left.val,t.right.val)

def namedCode (side : ℕ) (xs : Finset (DataIndex side)) : Finset ℕ :=
  xs.image (fun i => (dataIndex side i).val)

theorem term_support {side : ℕ} (t : SliceTerm side) :
    (support side (termCode t)).toFinset = namedCode side (sliceSupport t) := by
  have left : QuarticNumericData.firstGroup (5-(pairIndex t.allocation).val) =
      (opposite t.allocation).val.1.val := by
    rw [← opposite_index,first_read]
  have right : QuarticNumericData.secondGroup (5-(pairIndex t.allocation).val) =
      (opposite t.allocation).val.2.val := by
    rw [← opposite_index,second_read]
  unfold QuarticNumericModel.support termCode
  simp [left,right,namedCode,sliceSupport,leftCore,rightCore,Finset.image_insert,index_selector,index_aux,index_core]

theorem tags_support (side : ℕ) :
    (tags side).toFinset = namedCode side (polarityTags side) := by
  have expected : (Finset.univ.filter (fun g : Group => g.val<3)) = {0,1,2} := by decide
  unfold tags namedCode polarityTags
  rw [expected]
  simp [tagCoord,index_core,Finset.image_insert]

private theorem trace_code (fuel w : RSGRecognition.Word) (positive : 0 < w.length)
    (room : 2^w.length ≤ fuel.length) (a l r : Fin w.length) (square : Bool) (p : ℕ) :
    QuarticNumericModel.coefficient w (modulus fuel w) (p,square.toNat,a.val,l.val,r.val) =
      EIGSiteChecks.toBool (traceCoefficient square a l r) := by
  unfold QuarticNumericModel.coefficient traceCoefficient
  rw [modulus_correct fuel w positive room,QuarticNumericFieldOps.unitCode w a,
    QuarticNumericFieldOps.unitCode w l,QuarticNumericFieldOps.unitCode w r]
  cases square <;> simp [Bool.toNat,QuarticNumericFieldOps.field_product,QuarticNumericFieldOps.trace_correct,wordProduct]

private theorem trace_cast {n m : ℕ} (h : n=m) (a b c : Fin n) (s : Bool) :
    traceCoefficient s (a.cast h) (b.cast h) (c.cast h) = traceCoefficient s a b c := by
  subst m
  rfl

theorem term_coefficient (fuel : RSGRecognition.Word) {side : ℕ} (room : 2^(side+1) ≤ fuel.length)
    (t : SliceTerm side) :
    QuarticNumericModel.coefficient (coreTokens (fuel,side)) (modulus fuel (coreTokens (fuel,side))) (termCode t) =
      EIGSiteChecks.toBool (QuarticEffectiveModel.coefficient t) := by
  have fit : side+1 ≤ fuel.length := Nat.lt_two_pow_self.le.trans room
  let w := coreTokens (fuel,side)
  have width : w.length=side+1 := by
    unfold w coreTokens
    rw [List.length_take,Nat.min_eq_left fit]
  let a : Fin w.length := t.aux.cast width.symm
  let l : Fin w.length := t.left.cast width.symm
  let r : Fin w.length := t.right.cast width.symm
  have h := trace_code fuel w (by rw [width]; exact Nat.succ_pos _) (by rwa [width]) a l r t.squared
    (pairIndex t.allocation).val
  have same : traceCoefficient t.squared a l r = QuarticEffectiveModel.coefficient t := by
    unfold QuarticEffectiveModel.coefficient
    exact trace_cast width.symm t.aux t.left t.right t.squared
  exact h.trans (congrArg EIGSiteChecks.toBool same)

private def termEquiv (s : ℕ) :
    Pair × Bool × Fin (s+1) × Fin (s+1) × Fin (s+1) ≃ SliceTerm s where
  toFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  invFun t := (t.allocation,t.squared,t.aux,t.left,t.right)
  left_inv := by rintro ⟨p,b,a,l,r⟩; rfl
  right_inv := by rintro ⟨p,b,a,l,r⟩; rfl

private def allocated : List Pair := (List.finRange 6).map pairIndex.symm

private def bools : List Bool := [false,true]

private def axes (s : ℕ) : List (Fin (s+1)) := List.finRange (s+1)

private def productTerms (s : ℕ) :=
  allocated.product (bools.product ((axes s).product ((axes s).product (axes s))))

def termList (s : ℕ) : List (SliceTerm s) := (productTerms s).map (termEquiv s)

theorem mem_termList (s : ℕ) (t : SliceTerm s) : t ∈ termList s := by
  apply List.mem_map.mpr
  refine ⟨(termEquiv s).symm t,?_,(termEquiv s).apply_symm_apply t⟩
  unfold productTerms
  change (_,_ ,_,_,_) ∈ allocated ×ˢ (bools ×ˢ (axes s ×ˢ (axes s ×ˢ axes s)))
  simp only [List.mem_product]
  refine ⟨?_,?_,List.mem_finRange _,List.mem_finRange _,List.mem_finRange _⟩
  · exact List.mem_map.mpr ⟨pairIndex t.allocation,List.mem_finRange _,pairIndex.symm_apply_apply _⟩
  · cases t.squared <;> simp [bools,termEquiv]

theorem nodup_terms (s : ℕ) : (termList s).Nodup := by
  unfold termList productTerms
  apply List.Nodup.map (termEquiv s).injective
  have left : allocated.Nodup := List.Nodup.map pairIndex.symm.injective (List.nodup_finRange 6)
  have bs : bools.Nodup := by decide
  have coord : (axes s).Nodup := List.nodup_finRange (s+1)
  exact left.product (bs.product (coord.product (coord.product coord)))

private theorem product_map {A B C D : Type} (l : List A) (r : List B) (f : A → C) (g : B → D) :
    ((l.map f).product (r.map g)) = (l.product r).map (fun q => (f q.1,g q.2)) := by
  unfold List.product
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [List.map_map,Function.comp_def]

theorem terms_exact (fuel : RSGRecognition.Word) (s : ℕ) (fit : s+1 ≤ fuel.length) :
    terms (fuel,s) = (termList s).map termCode := by
  have w : (coreTokens (fuel,s)).length = s+1 := by
    rw [coreTokens,List.length_take,Nat.min_eq_left fit]
  have opts : bools.map Bool.toNat = [0,1] := rfl
  have alloc : allocated.map (fun p => (pairIndex p).val) = List.range 6 := by
    unfold allocated
    rw [List.map_map,← EIGNumericRuntime.finRange_vals]
    apply List.map_congr_left
    intro i _
    simp
  have coords : (axes s).map Fin.val = List.range (s+1) := EIGNumericRuntime.finRange_vals (s+1)
  unfold terms coreTriples indices termList
  rw [w,← opts,← alloc,← coords]
  change ((allocated.map fun p => (pairIndex p).val).product ((bools.map Bool.toNat).product
    (((axes s).map Fin.val).product (((axes s).map Fin.val).product ((axes s).map Fin.val))))) = _
  simp only [product_map,productTerms,List.map_map,Function.comp_def]
  rfl

private theorem sum_terms (s : ℕ) (f : SliceTerm s → Bit) :
    ((termList s).map f).sum = ∑ t : SliceTerm s, f t := by
  classical
  let ts : Finset (SliceTerm s) := ⟨(termList s : Multiset (SliceTerm s)),nodup_terms s⟩
  have full : ts = Finset.univ := by
    ext t
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      change t ∈ (termList s : Multiset (SliceTerm s))
      exact mem_termList s t
  calc
    ((termList s).map f).sum = ∑ t ∈ ts, f t := rfl
    _ = _ := by rw [full]

theorem prepared_exact (fuel : RSGRecognition.Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length) :
    prepared (fuel,s) =
      (tags s,true)::(termList s).map (fun t => (support s (termCode t),EIGSiteChecks.toBool (QuarticEffectiveModel.coefficient t))) := by
  unfold prepared
  rw [terms_exact fuel s (Nat.lt_two_pow_self.le.trans room)]
  dsimp only [Prod.fst,Prod.snd]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def,term_coefficient fuel room t]

private theorem bit_one_or_zero (b : Bit) : b=1 ∨ b=0 := by revert b; decide

private theorem coded_members {n : ℕ} (T : Finset (Fin n)) (xs : List ℕ)
    (codes : xs.toFinset = T.image Fin.val) (i : Fin n) : i.val ∈ xs ↔ i ∈ T := by
  rw [← List.mem_toFinset,codes,Finset.mem_image]
  exact ⟨fun ⟨j,p,e⟩ => Fin.ext e ▸ p,fun h => ⟨i,h,rfl⟩⟩

private theorem derivative_mask {n : ℕ} (T : Finset (Fin n)) (xs : List ℕ)
    (codes : xs.toFinset = T.image Fin.val) (p : Bit) (i : Fin n) (x : Cube n) :
    fromBool (derivativeTerm (xs,EIGSiteChecks.toBool p) i.val (vectorCode x)) =
      p*(if i ∈ T then monomial (T.erase i) x else 0) := by
  have active : QuarticNumericModel.contains xs i.val = true ↔ i ∈ T :=
    (contains_exact xs i.val).trans (coded_members T xs codes i)
  have covered :
      xs.all (fun j => decide (j=i.val) || (vectorCode x).testBit j) = true ↔
        ∀ j ∈ T.erase i, x j=1 := by
    rw [List.all_eq_true]
    constructor
    · intro yes j hj
      obtain ⟨apart,mem⟩ := Finset.mem_erase.mp hj
      have ne : j.val≠i.val := fun h => apart (Fin.ext h)
      have read := yes j.val ((coded_members T xs codes j).mpr mem)
      rw [codeBit x j] at read
      simpa [ne,EIGSiteChecks.toBool] using read
    · intro all j hj
      have jmem : j ∈ T.image Fin.val := by
        rw [← codes]
        exact List.mem_toFinset.mpr hj
      obtain ⟨k,inside,eq⟩ := Finset.mem_image.mp jmem
      subst j
      by_cases same : k=i
      · simp [same]
      · have h := all k (Finset.mem_erase.mpr ⟨same,inside⟩)
        simp [codeBit x k,EIGSiteChecks.toBool,h]
  rw [derivativeTerm]
  by_cases present : i ∈ T
  · rw [if_pos present,active.mpr present]
    by_cases all : ∀ j ∈ T.erase i, x j=1
    · have prod : monomial (T.erase i) x=1 := Finset.prod_eq_one all
      rw [covered.mpr all,prod,mul_one]
      simp
    · have no : xs.all (fun j => decide (j=i.val) || (vectorCode x).testBit j) = false :=
        Bool.eq_false_iff.mpr (fun yes => all (covered.mp yes))
      push_neg at all
      obtain ⟨j,inside,away⟩ := all
      have zero : x j=0 := (bit_one_or_zero (x j)).resolve_left away
      have prod : monomial (T.erase i) x=0 := Finset.prod_eq_zero inside zero
      rw [no,prod,mul_zero]
      simp
  · have falseBit : QuarticNumericModel.contains xs i.val = false :=
      Bool.eq_false_iff.mpr (fun yes => present (active.mp yes))
    rw [if_neg present,falseBit,mul_zero]
    simp

private theorem named_as_coordinates (s : ℕ) (T : Finset (DataIndex s)) :
    namedCode s T = (T.map (QuarticSliceCoefficients.index s).toEmbedding).image Fin.val := by
  rw [namedCode,Finset.map_eq_image,Finset.image_image,QuarticSliceCoefficients.index_is_effective]
  rfl

private theorem gradient_split (s : ℕ) (x : Cube (dataWidth s)) (i : Fin (dataWidth s)) :
    let f := fun T : Finset (Fin (dataWidth s)) => if i ∈ T then monomial (T.erase i) x else 0
    CubicGauge.gradient (QuarticEffectiveModel.model s) x i =
      f ((polarityTags s).map (QuarticSliceCoefficients.index s).toEmbedding) +
      ∑ t : SliceTerm s, QuarticEffectiveModel.coefficient t *
        f ((sliceSupport t).map (QuarticSliceCoefficients.index s).toEmbedding) := by
  let E := (QuarticSliceCoefficients.index s).toEmbedding
  let F (T : Finset (Fin (dataWidth s))) := if i ∈ T then monomial (T.erase i) x else 0
  change eval (derivative i (QuarticEffectiveModel.model s)) x = _
  rw [derivative_eval,eval_flip_formula]
  have replace : (∑ T : Finset (Fin (dataWidth s)), if i ∈ T then QuarticEffectiveModel.model s T *
      monomial (T.erase i) x else 0) = ∑ T : Finset (Fin (dataWidth s)), QuarticEffectiveModel.model s T * F T := by
    apply Finset.sum_congr rfl
    intro T _
    by_cases p : i ∈ T <;> simp [F,p]
  rw [replace]
  have bij (T : Finset (Fin (dataWidth s))) (U : Finset (DataIndex s)) :
      T.map (QuarticSliceCoefficients.index s).symm.toEmbedding=U ↔ T=U.map E := by
    constructor
    · intro h
      rw [← h,Finset.map_map]
      ext j
      simp [E]
    · intro h
      rw [h,Finset.map_map]
      ext j
      simp [E]
  have model (T : Finset (Fin (dataWidth s))) :
      QuarticEffectiveModel.model s T =
        (if T=(polarityTags s).map E then 1 else 0) +
        ∑ t : SliceTerm s, if T=(sliceSupport t).map E then QuarticEffectiveModel.coefficient t else 0 := by
    unfold QuarticEffectiveModel.model QuarticEffectiveModel.fixed QuarticSliceCoefficients.fixedCubic
    simp only [bij]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have oriented : sliceSupport t = T.map (QuarticSliceCoefficients.index s).symm.toEmbedding ↔
        T=(sliceSupport t).map E := eq_comm.trans (bij T (sliceSupport t))
    simp only [oriented]
  simp only [model,add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single ((polarityTags s).map E)]
    · simp only [if_true,one_mul,F,E]
    · intro T _ h
      simp [h]
    · simp
  · rw [show (∑ T : Finset (Fin (dataWidth s)),
        (∑ t : SliceTerm s, if T=(sliceSupport t).map E then QuarticEffectiveModel.coefficient t else 0)*F T) =
      ∑ T : Finset (Fin (dataWidth s)), ∑ t : SliceTerm s,
        (if T=(sliceSupport t).map E then QuarticEffectiveModel.coefficient t else 0)*F T from
        Finset.sum_congr rfl (fun T _ => Finset.sum_mul _ _ _),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single ((sliceSupport t).map E)]
    · simp only [if_true,F,E]
    · intro T _ h
      simp [h]
    · simp

theorem gradient_bit_exact (fuel : RSGRecognition.Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length)
    (x : Cube (dataWidth s)) (i : Fin (dataWidth s)) :
    gradientBit (prepared (fuel,s)) i.val (vectorCode x) =
      EIGSiteChecks.toBool (CubicGauge.gradient (QuarticEffectiveModel.model s) x i) := by
  let F (T : Finset (Fin (dataWidth s))) := if i ∈ T then monomial (T.erase i) x else 0
  have read := gradient_split s x i
  unfold gradientBit xorSum
  rw [prepared_exact fuel s room,List.map_cons,List.foldl_cons,Bool.false_xor,xorFold_bits,read]
  have tag := derivative_mask _ _ ((tags_support s).trans (named_as_coordinates s _)) 1 i x
  change fromBool (derivativeTerm (tags s,true) i.val (vectorCode x)) = _ at tag
  have term (t : SliceTerm s) :=
    derivative_mask _ _ ((term_support t).trans (named_as_coordinates s _)) (QuarticEffectiveModel.coefficient t) i x
  simp only [List.map_map,Function.comp_def,tag,one_mul,term,sum_terms]

theorem gradient_exact (fuel width : RSGRecognition.Word) (s : ℕ) (room : 2^(s+1) ≤ fuel.length)
    (size : width.length = dataWidth s) (x : Cube (dataWidth s)) :
    QuarticNumericModel.gradient width (prepared (fuel,s)) (vectorCode x) =
      vectorCode (CubicGauge.gradient (QuarticEffectiveModel.model s) x) := by
  unfold QuarticNumericModel.gradient indices
  rw [size,index_map,pack_list]
  unfold pack vectorCode
  exact congrArg (EIGBinaryAddress.number _) (funext (gradient_bit_exact fuel s room x))

end RSGPaper.QuarticNumericModelCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericCouplers
open QuarticNumericModelCorrect
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericDataCorrect
open QuarticNumericEnumerations
open QuarticLiteralDirection (Data)
open QuarticCoreProjection

theorem measured_exact (x : Config) (room : Room x) (modelRoom : 2^(x.2.1+1) ≤ x.1.length)
    (u l p : Data x.2.1) :
    measured (x,QuarticNumericModel.prepared (x.1,x.2.1)) (vectorCode u) (vectorCode l) (vectorCode p) =
      EIGSiteChecks.toBool (QuarticAuxSlope.measured (QuarticEffectiveModel.model x.2.1) u (CubicGauge.dotLinear l) p) := by
  unfold measured QuarticAuxSlope.measured
  simp only [Prod.fst,Prod.snd,← vectorCode_add,gradient_exact x.1 (dataFuel x) x.2.1 modelRoom (data_fuel_width x room)]
  rw [aux_part_exact x room,data_dot x room,CubicGauge.dotLinear_read,QuarticJointGuards.delta,add_comm u p]

end RSGPaper.QuarticNumericAuxCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace RSGPaper.QuarticNumericBasicGuardCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGSiteChecks
open CubicGauge
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticGuardTable
open QuarticGuardEntries
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data Position)

private theorem pair_basis {n : ℕ} (i : Fin n) : EIGLinearSystem.basis i = e i := by
  ext j
  by_cases h : j=i
  · simp [EIGLinearSystem.basis,e,indicator,h]
  · simp [EIGLinearSystem.basis,e,indicator,h,Pi.single_eq_of_ne h]

theorem data_unit (x : Config) (room : Room x) (i : Fin (dataWidth x.2.1)) :
    unit x i.val = vectorCode (e i) := by
  rw [← pair_basis]
  exact unit_exact x (data_fit x room) i

variable {x : Config}
variable {cs : List (Clause x.2.1)} {j : Channel} {copy : Bool}

end RSGPaper.QuarticNumericBasicGuardCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCoordinates
open QuarticNumericCouplers
open QuarticNumericModelCorrect
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericDataCorrect
open QuarticNumericEnumerations
open QuarticLiteralDirection (Data)
open QuarticCoreProjection
open QuarticNumericNative (unit)

theorem auxiliary_mask_proved (x : Config) (room : Room x) (modelRoom : 2^(x.2.1+1) ≤ x.1.length)
    (u l : Data x.2.1) (ann : QuarticAuxJoint.Ann u (CubicGauge.dotLinear l)) :
    auxiliaryMask (x,QuarticNumericModel.prepared (x.1,x.2.1)) (vectorCode u) (vectorCode l) =
      vectorCode (rowCoefficients x.2.1 (QuarticAuxSlope.slope (QuarticAuxJoint.model x.2.1)
        u (CubicGauge.dotLinear l) ann)) := by
  unfold auxiliaryMask
  rw [data_axes x room,EIGNumericRuntime.finRange_vals,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  apply congrArg (EIGBinaryAddress.number _)
  funext i
  let input := (x,QuarticNumericModel.prepared (x.1,x.2.1))
  let L := CubicGauge.dotLinear l
  let P := QuarticAuxJoint.model x.2.1
  let S := QuarticAuxSlope.slope P u L ann
  change (measured input (vectorCode u) (vectorCode l) (unit x i.val) ^^
    measured input (vectorCode u) (vectorCode l) 0) = EIGSiteChecks.toBool (S (e i))
  rw [QuarticNumericBasicGuardCorrect.data_unit x room,← vectorCode_zero (dataWidth x.2.1)]
  have reads (p : Data x.2.1) :
      measured input (vectorCode u) (vectorCode l) (vectorCode p) =
        EIGSiteChecks.toBool (QuarticAuxSlope.measured P u L p) := by
    have same := congrArg (fun Q => EIGSiteChecks.toBool (QuarticAuxSlope.measured Q u L p))
      (QuarticEffectiveModel.model_correct x.2.1)
    exact (measured_exact x room modelRoom u l p).trans same
  rw [reads (e i),reads 0,← EIGLinearSystem.toBool_add]
  apply congrArg EIGSiteChecks.toBool
  have expand : QuarticAuxSlope.measured P u L (e i) = QuarticAuxSlope.measured P u L 0+S (e i) :=
    QuarticAuxSlope.read_slope P u L ann (e i)
  rw [expand,add_comm (QuarticAuxSlope.measured P u L 0) (S (e i)),add_assoc,
    QuarticCayley.double,add_zero]

end RSGPaper.QuarticNumericAuxCorrect

end

theorem solution :
∀ (x : RSGPaper.QuarticNumericDirections.Config),
  RSGPaper.QuarticNumericNativeCorrect.Room x →
    2 ^ (x.2.1 + 1) ≤ List.length x.1 →
      ∀ (u l : RSGPaper.QuarticLiteralDirection.Data x.2.1)
        (ann : RSGPaper.QuarticAuxJoint.Ann u (RSGPaper.CubicGauge.dotLinear l)),
        RSGPaper.QuarticNumericCouplers.auxiliaryMask (x, RSGPaper.QuarticNumericModel.prepared (x.1, x.2.1))
            (RSGPaper.ChartNumericInput.vectorCode u) (RSGPaper.ChartNumericInput.vectorCode l) =
          RSGPaper.ChartNumericInput.vectorCode
            (RSGPaper.QuarticNumericAuxCorrect.rowCoefficients x.2.1
              (RSGPaper.QuarticAuxSlope.slope (RSGPaper.QuarticAuxJoint.model x.2.1) u (RSGPaper.CubicGauge.dotLinear l)
                ann)) := by
  exact RSGPaper.QuarticNumericAuxCorrect.auxiliary_mask_proved
#print axioms solution
