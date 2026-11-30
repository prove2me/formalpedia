-- Prove2me | solution 1 for RSGPaper.QuarticNumericClauseRowsCorrect.quadratic_list
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:27:28.694293+00:00
-- url     : https://prove2.me/submissions/36fb08b1-802b-4d08-9e17-084d46b6d249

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
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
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

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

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

namespace RSGPaper.QuarticBinaryField

end RSGPaper.QuarticBinaryField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem real_ne_tag {side : ℕ} (a b : Group) (i : Fin side) : realCoord a i ≠ tagCoord side b := by
  intro equal
  have depths := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj equal)).2
  change i.val = side at depths
  omega

theorem tags_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    tagCoord side g ∈ literalSupport slot negative ↔ negative = true ∧ g.val < 3 := by
  have not_real : tagCoord side g ∉ Finset.univ.image (fun j => realCoord j (slot j)) := by
    intro inside
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp inside
    exact real_ne_tag j g (slot j) eq
  have tag_read : tagCoord side g ∈ polarityTags side ↔ g.val < 3 := by
    constructor
    · intro inside
      obtain ⟨j,selected,eq⟩ := Finset.mem_image.mp inside
      have same : j = g := congrArg dataGroup eq
      exact same ▸ (Finset.mem_filter.mp selected).2
    · intro selected
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩)
  cases negative <;> simp [literalSupport,not_real,tag_read]

end RSGPaper.QuarticChannelLayout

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
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

theorem dot_split (n m : ℕ) (x y : Cube (n+m)) :
    CubicGauge.dot x y = CubicGauge.dot ((splitCube n m) x).1 ((splitCube n m) y).1 +
      CubicGauge.dot ((splitCube n m) x).2 ((splitCube n m) y).2 := by
  unfold CubicGauge.dot
  exact Fin.sum_univ_add (fun j => x j*y j)

end RSGPaper.QuarticNativeSecond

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
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticEffectiveDirections

open BooleanMonomials
open QuarticBinaryField
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticNativeSecond
open QuarticFieldCoordinates
open QuarticGuardTable
open QuarticEffectiveSteps

variable {side : ℕ}

end RSGPaper.QuarticEffectiveDirections

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace RSGPaper.QuarticEffectiveSecond

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticFieldCoordinates
open QuarticBinaryField
open QuarticEffectiveDirections
open QuarticGuardClauseEntries
open QuarticSecondCorrection (Native)

end RSGPaper.QuarticEffectiveSecond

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

private theorem zeroCode (d : ℕ) : pack (QuarticBinaryField.zeroWord d) = 0 :=
  EIGBinaryAddress.number_false d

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

theorem cube_correct (w : Width) (a : QuarticBinaryField.Word w.length) :
    cube w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) = pack (QuarticBinaryField.wordCube a) := by
  rw [cube,field_product,field_product]
  rfl

private theorem pack_add {d : ℕ} (a b : QuarticBinaryField.Word d) :
    pack (QuarticBinaryField.wordAdd a b) = (pack a ^^^ pack b) :=
  number_xor d a b

theorem polar_correct (w : Width) (a b : QuarticBinaryField.Word w.length) :
    polar w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) (pack b) =
      pack (QuarticBinaryField.wordPolar a b) := by
  unfold polar QuarticBinaryField.wordPolar
  rw [field_product,field_product,field_product,field_product,pack_add]

private theorem xor_acc (l : List ℕ) (init : ℕ) :
    l.foldl (· ^^^ ·) init = (init ^^^ xorCodes l) := by
  induction l generalizing init with
  | nil => simp [xorCodes]
  | cons b l ih =>
    rw [List.foldl_cons,ih]
    have contrib : xorCodes (b::l) = (b ^^^ xorCodes l) := by
      unfold xorCodes
      rw [List.foldl_cons,Nat.zero_xor]
      exact ih b
    rw [contrib,Nat.xor_assoc]

private theorem xor_code_cons (a : ℕ) (l : List ℕ) : xorCodes (a::l) = (a ^^^ xorCodes l) := by
  unfold xorCodes
  rw [List.foldl_cons,Nat.zero_xor]
  exact xor_acc l a

private theorem xor_words {d : ℕ} (l : List (QuarticBinaryField.Word d)) :
    xorCodes (l.map pack) = pack (QuarticBinaryField.wordSum l) := by
  induction l with
  | nil => exact (zeroCode d).symm
  | cons a l ih =>
    rw [List.map_cons,xor_code_cons,ih,QuarticBinaryField.wordSum,pack_add]

theorem squarefree_correct (w : Width) (a : QuarticBinaryField.Word w.length) :
    squarefree w (pack (QuarticBinaryField.irreducibleWord w.length)) (pack a) =
      pack (QuarticBinaryField.wordSquarefree a) := by
  unfold squarefree QuarticBinaryField.wordSquarefree indices
  rw [cube_correct,index_map,pack_add,← xor_words,List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext j
  have bit := number_testBit w.length a j
  change (pack a).testBit j.val = a j at bit
  rw [bit,unitCode]
  cases h : a j <;> simp [h,zeroCode,cube_correct,Function.comp_def]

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

theorem splice_correct (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (lo : Cube n) (hi : Cube m) :
    splice fuel n (vectorCode lo) (vectorCode hi) = vectorCode ((splitCube n m).symm (lo,hi)) := by
  rw [splice,cap_eq _ enough]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow_mul_add _ (vectorCode_lt lo)]
  by_cases lower : k < n
  · have total : k < n+m := by omega
    have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
    have left := number_testBit n (fun i => decide (lo i = 1)) ⟨k,lower⟩
    change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
    change (vectorCode lo).testBit k = _ at left
    rw [right,left,if_pos lower]
    have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k,lower⟩ : Fin n).castAdd m := rfl
    have value := congrArg (fun pair : Cube n × Cube m => pair.1 ⟨k,lower⟩)
      ((splitCube n m).apply_symm_apply (lo,hi))
    change ((splitCube n m).symm (lo,hi)) ((⟨k,lower⟩ : Fin n).castAdd m) = _ at value
    rw [fin,value]
  · rw [if_neg lower]
    by_cases total : k < n+m
    · have upper : k-n < m := by omega
      have right := number_testBit (n+m) (fun i => decide (((splitCube n m).symm (lo,hi)) i = 1)) ⟨k,total⟩
      have left := number_testBit m (fun i => decide (hi i = 1)) ⟨k-n,upper⟩
      change (vectorCode ((splitCube n m).symm (lo,hi))).testBit k = _ at right
      change (vectorCode hi).testBit (k-n) = _ at left
      rw [right,left]
      have fin : (⟨k,total⟩ : Fin (n+m)) = (⟨k-n,upper⟩ : Fin m).natAdd n := by apply Fin.ext; simp; omega
      have value := congrArg (fun pair : Cube n × Cube m => pair.2 ⟨k-n,upper⟩)
        ((splitCube n m).apply_symm_apply (lo,hi))
      change ((splitCube n m).symm (lo,hi)) ((⟨k-n,upper⟩ : Fin m).natAdd n) = _ at value
      rw [fin,value]
    · have first : vectorCode hi < 2^(k-n) :=
        (vectorCode_lt hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have other : vectorCode ((splitCube n m).symm (lo,hi)) < 2^k :=
        (vectorCode_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow first,Nat.testBit_lt_two_pow other]

theorem slice_low (fuel : Word) {n m : ℕ} (enough : n ≤ fuel.length) (v : Cube (n+m)) :
    slice fuel 0 n (vectorCode v) = vectorCode ((splitCube n m v).1) := by
  let p := splitCube n m v
  have exactCode := splice_correct fuel enough p.1 p.2
  rw [show (splitCube n m).symm (p.1,p.2) = v from (splitCube n m).symm_apply_apply v] at exactCode
  rw [← exactCode,splice,slice,cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one,cap_eq _ enough]
  have h := vectorCode_lt p.1
  simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  rfl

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

theorem group_read {side : ℕ} (i : DataIndex side) :
    group side (dataIndex side i).val = (dataGroup i).val := by
  rcases i with ⟨g,i⟩ | p | ⟨p,b,i⟩
  · rw [index_core]
    unfold group
    dsimp only
    rw [if_pos (core_small g i),core,Nat.mul_comm g.val,Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    rfl
  · change group side (dataIndex side (QuarticChannelLayout.selector p)).val = p.val.1.val
    rw [index_selector]
    unfold group QuarticNumericData.selector
    dsimp only
    have inside : 4*(side+1)+(pairIndex p).val < 4*(side+1)+6 := by have := (pairIndex p).isLt; omega
    rw [if_neg (by omega),if_pos inside,Nat.add_sub_cancel_left,first_read]
  · change group side (dataIndex side (auxiliary p b i)).val = p.val.2.val
    rw [index_aux]
    unfold group aux
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),Nat.add_assoc (4*(side+1)+6),
      Nat.add_sub_cancel_left,Nat.mul_comm (2*(pairIndex p).val+b.toNat),Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
    have read : (2*(pairIndex p).val+b.toNat)/2 = (pairIndex p).val := by cases b <;> simp [Bool.toNat] <;> omega
    rw [read,second_read]

private theorem readCoord (side : ℕ) (positive : 0 < side) {k : ℕ} (s : Fin k → Fin side) (j : Fin k) :
    ((functionIndex side k s).val / side^j.val)%side = (s j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    let tail (i : Fin k) := s i.succ
    let low := (s 0).val
    let high := (functionIndex side k tail).val
    have encoded : (functionIndex side (k+1) s).val = high*side+low := by
      change low+side*high = _
      ring
    rw [encoded]
    have divide : (high*side+low)/side = high := by
      rw [Nat.mul_comm high side,Nat.mul_add_div positive,Nat.div_eq_of_lt (s 0).isLt,add_zero]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero,pow_zero,Nat.div_one]
      rw [Nat.mul_comm high side,Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (s 0).isLt
    · simp only [Fin.val_succ,pow_succ]
      rw [Nat.mul_comm (side^j.val) side,← Nat.div_div_eq_div_mul,divide]
      exact ih tail j

theorem digit_read {side : ℕ} (positive : 0 < side) (s : Slot side) (g : Group) :
    digit side (functionIndex side 4 s).val g.val = (s g).val := by
  have same := readCoord side positive s g
  fin_cases g <;> simpa [digit,pow_succ] using same

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open BooleanMonomials

theorem group_coord (side : ℕ) (i : Fin (dataWidth side)) :
    group side i.val = (QuarticLiteralDirection.group side i).val := by
  let j := (dataIndex side).symm i
  have indexEq : dataIndex side j=i := (dataIndex side).apply_symm_apply i
  have read := group_read j
  rw [indexEq] at read
  simpa [QuarticLiteralDirection.group,QuarticSliceCoefficients.index,j] using read

private theorem literal_at_core {side : ℕ} (positive : 0 < side) (s : Slot side) (negative : Bool)
    (g : Group) (i : Fin (side+1)) :
    literalBit side (functionIndex side 4 s).val negative (core side g.val i.val) = true ↔
      Sum.inl (g,i) ∈ literalSupport s negative := by
  have d : core side g.val i.val / (side+1) = g.val := by
    rw [core,Nat.mul_comm g.val,Nat.mul_add_div (Nat.succ_pos side),Nat.div_eq_of_lt i.isLt,add_zero]
  have m : core side g.val i.val % (side+1) = i.val := by
    rw [core,Nat.mul_comm g.val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  simp only [literalBit,m,d,digit_read positive s g,g.isLt,decide_true,Bool.true_and,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases real : i.val < side
  · change (_ ∧ _) ∨ _ ↔ realCoord g ⟨i.val,real⟩ ∈ _
    have noTag : realCoord g (⟨i.val,real⟩ : Fin side) ∉ polarityTags side := by
      intro h
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
      exact real_ne_tag g j ⟨i.val,real⟩ eq.symm
    have exactReal : realCoord g (⟨i.val,real⟩ : Fin side) ∈
        Finset.univ.image (fun j => realCoord j (s j)) ↔ i.val=(s g).val := by
      constructor
      · intro h
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
        have same : j=g := congrArg dataGroup eq
        subst j
        exact (congrArg Fin.val (Prod.mk.inj (Sum.inl.inj eq)).2).symm
      · intro eq
        have same : (⟨i.val,real⟩ : Fin side) = s g := Fin.ext eq
        rw [same]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have ne : i.val ≠ side := by omega
    cases negative <;> simp [literalSupport,real,ne,noTag,exactReal]
  · have eq : i.val=side := by have := i.isLt; omega
    have same : i = (⟨side,Nat.lt_succ_self side⟩ : Fin (side+1)) := Fin.ext eq
    change _ ↔ (Sum.inl (g,i) : DataIndex side) ∈ _
    rw [same]
    change _ ↔ tagCoord side g ∈ _
    rw [tags_support]
    simp [real,eq,and_assoc]

private theorem noncore_not_in_support {side : ℕ} (s : Slot side) (negative : Bool) (a : _) :
    (Sum.inr a : DataIndex side) ∉ literalSupport s negative := by
  simp only [literalSupport,Finset.mem_union]
  have left : (Sum.inr a : DataIndex side) ∉ Finset.univ.image (fun j => realCoord j (s j)) := by
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    change Sum.inl _ = Sum.inr _ at eq
    cases eq
  have right : (Sum.inr a : DataIndex side) ∉ polarityTags side := by
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    change Sum.inl _ = Sum.inr _ at eq
    cases eq
  cases negative <;> simp [left,right]

theorem literal_correct (fuel : Word) {side : ℕ} (positive : 0 < side) (room : dataWidth side ≤ fuel.length)
    (s : Slot side) (negative : Bool) :
    literal fuel side (functionIndex side 4 s).val negative = vectorCode (QuarticLiteralDirection.literal s negative) := by
  have len : (widthTokens fuel side).length = dataWidth side := by simp [widthTokens,coreWidth,List.length_take,Nat.min_eq_left room]
  unfold literal QuarticNumericField.indices
  rw [len,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  congr 1
  funext i
  let j := (dataIndex side).symm i
  have ri : dataIndex side j=i := (dataIndex side).apply_symm_apply i
  rw [← ri]
  have truth : (QuarticLiteralDirection.literal s negative (dataIndex side j)=1) ↔ j ∈ literalSupport s negative := by
    unfold QuarticLiteralDirection.literal indicator
    have reads : (dataIndex side j) ∈ (literalSupport s negative).map
        (QuarticSliceCoefficients.index side).toEmbedding ↔ j ∈ literalSupport s negative := by
      rw [QuarticSliceCoefficients.index_is_effective]
      simp
    by_cases h : j ∈ literalSupport s negative <;> simp [QuarticSliceCoefficients.index_is_effective,h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,truth]
  rcases j with ⟨g,k⟩|p|⟨p,b,k⟩
  · rw [index_core]
    exact literal_at_core positive s negative g k
  · change literalBit side _ negative (dataIndex side (QuarticChannelLayout.selector p)).val = true ↔ _
    rw [index_selector]
    have q : ¬ (selector side (pairIndex p).val)/(side+1) < 4 := by
      have v : 4*(side+1) ≤ selector side (pairIndex p).val := Nat.le_add_right _ _
      exact not_lt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos side)).mpr v)
    simp [literalBit,q,noncore_not_in_support]
  · change literalBit side _ negative (dataIndex side (auxiliary p b k)).val = true ↔ _
    rw [index_aux]
    have q : ¬ (aux side (pairIndex p).val b.toNat k.val)/(side+1) < 4 := by
      have v : 4*(side+1) ≤ aux side (pairIndex p).val b.toNat k.val := by unfold aux; omega
      exact not_lt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos side)).mpr v)
    simp [literalBit,q,noncore_not_in_support]

theorem exclude_correct (fuel : Word) {side : ℕ} (room : dataWidth side ≤ fuel.length)
    (selected : Group) (x : QuarticLiteralDirection.Data side) :
    exclude fuel side selected.val (vectorCode x) =
      vectorCode (QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) selected x) := by
  have len : (widthTokens fuel side).length = dataWidth side := by simp [widthTokens,coreWidth,List.length_take,Nat.min_eq_left room]
  unfold exclude QuarticNumericField.indices
  rw [len,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  congr 1
  funext i
  unfold excludeBit QuarticClauseBit.excludeGroup
  rw [group_coord]
  have bit := EIGNumericBits.number_testBit (dataWidth side) (fun j => decide (x j=1)) i
  rw [bit]
  by_cases same : QuarticLiteralDirection.group side i=selected
  · simp [same]
  · have different : (QuarticLiteralDirection.group side i).val ≠ selected.val := fun q => same (Fin.ext q)
    simp [same,different]

end RSGPaper.QuarticNumericDataCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericClauseInput

open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticNumericGuards
open QuarticNumericDirections
open QuarticNumericDataCorrect
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open QuarticGraphSteps
open RSGRecognition

theorem channelInput_exact (x : Config) (room : dataWidth x.2.1 ≤ x.1.length) (positive : 0 < x.2.1)
    (c : RawGuardClause) (valid : ValidClause x.2.1 c) (j : Channel) :
    channelInput x j.val c =
      ((decode x.2.1 c j).isSome, vectorCode (QuarticGuardTable.clauseInput (decode x.2.1 c j))) := by
  let pred : RawGuardLiteral → Bool := fun l => decide (l.1=j.val)
  have test : getElem? c (literalIndex j.val c) = c.find? pred := (List.find?_eq_getElem?_findIdx).symm
  cases entry : c.find? pred with
  | none =>
    have miss : ¬ literalIndex j.val c < c.length := by
      intro known
      rw [List.getElem?_eq_getElem known,entry] at test
      contradiction
    have absent : decode x.2.1 c j = none := by
      unfold decode
      rw [show c.find? (fun l => decide (l.1=j.val)) = none from entry]
      rfl
    rw [channelInput,if_neg miss,absent]
    simp [QuarticGuardTable.clauseInput,vectorCode_zero]
  | some l =>
    have found : literalIndex j.val c < c.length := by
      by_contra no
      rw [List.getElem?_eq_none (Nat.le_of_not_gt no),entry] at test
      contradiction
    have inside := valid l (List.mem_of_find?_eq_some entry)
    let s : Slot x.2.1 := (functionIndex x.2.1 4).symm ⟨l.2.1,inside⟩
    have slotCode : (functionIndex x.2.1 4 s).val=l.2.1 := congrArg Fin.val
      ((functionIndex x.2.1 4).apply_symm_apply ⟨l.2.1,inside⟩)
    have input : decode x.2.1 c j = some (s,l.2.2) := by
      unfold decode
      rw [show c.find? (fun l => decide (l.1=j.val)) = some l from entry]
      simp [inside,s]
    rw [channelInput,if_pos found,test,entry,input]
    simp only [Option.getD_some,Option.isSome_some,QuarticGuardTable.clauseInput]
    rw [← slotCode, literal_correct x.1 positive room s l.2.2]

end RSGPaper.QuarticNumericClauseInput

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

theorem field_width (side : ℕ) : fieldSize side = fieldWidth (dataWidth side) := by
  unfold fieldSize fieldWidth QuarticNumericData.coreWidth
  omega

theorem native_width (side : ℕ) : nativeSize side = firstWidth side := by
  unfold nativeSize firstWidth nativeWidth
  rw [field_width]
  omega

theorem position_width (side : ℕ) : positionSize side = posWidth side := by
  unfold positionSize posWidth positionWidth
  rw [native_width]
  omega

theorem one_code (bit : Bit) : vectorCode (oneCube.symm bit) = (EIGSiteChecks.toBool bit).toNat := by
  revert bit
  decide

theorem native_fit (x : Config) (room : Room x) : firstWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ room
  unfold posWidth positionWidth
  omega

theorem data_fit (x : Config) (room : Room x) : dataWidth x.2.1 ≤ x.1.length := by
  apply le_trans _ (native_fit x room)
  unfold firstWidth nativeWidth fieldWidth
  omega

theorem assemble_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    assemble x (vectorCode p.1) (vectorCode p.2.1) (EIGSiteChecks.toBool p.2.2) = nativeCode x.2.1 p := by
  let n := firstWidth x.2.1
  unfold assemble nativeCode
  rw [native_width,← one_code p.2.2]
  rw [splice_correct _ (native_fit x room),splice_correct _ (native_fit x room)]
  rfl

theorem lower_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    lower x (nativeCode x.2.1 p) = vectorCode p.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  rw [lower,native_width]
  change slice x.1 0 n (vectorCode ((splitCube n (n+1)).symm (p.1,a))) = _
  have h := slice_low x.1 (n := n) (m := n+1) (native_fit x room) ((splitCube n (n+1)).symm (p.1,a))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem upper_exact (x : Config) (room : Room x) (p : QuarticLiteralDirection.Position x.2.1) :
    upper x (nativeCode x.2.1 p) = vectorCode p.2.1 := by
  let n := firstWidth x.2.1
  let a := (splitCube n 1).symm (p.2.1,oneCube.symm p.2.2)
  have fit : n ≤ x.1.length := native_fit x room
  have q : nativeCode x.2.1 p = 2^n*vectorCode a+vectorCode p.1 := by
    change vectorCode ((splitCube n (n+1)).symm (p.1,a)) = _
    have h := splice_correct x.1 fit p.1 a
    rw [splice,cap_eq _ fit] at h
    exact h.symm
  have quotient : (nativeCode x.2.1 p) / cap x.1 n = vectorCode a := by
    rw [q,cap_eq _ fit,Nat.mul_add_div (Nat.two_pow_pos n),Nat.div_eq_of_lt (vectorCode_lt p.1),add_zero]
  rw [upper,native_width,slice]
  change (nativeCode x.2.1 p / cap x.1 n) % cap x.1 n = _
  rw [quotient]
  have low := slice_low x.1 (m := 1) fit a
  unfold slice at low
  rw [cap_eq _ (Nat.zero_le _),pow_zero,Nat.div_one] at low
  rw [low,show (splitCube n 1) a = (p.2.1,oneCube.symm p.2.2) from LinearEquiv.apply_symm_apply _ _]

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

theorem pairing_exact (x : Config) (room : Room x) (p q : QuarticLiteralDirection.Position x.2.1) :
    pairing x (nativeCode x.2.1 p) (nativeCode x.2.1 q) = EIGSiteChecks.toBool (QuarticFirstPolar.pairing p q) := by
  let n := firstWidth x.2.1
  let E := positionEquiv n
  have width : (tokens x).length = positionWidth n := by
    rw [tokens,position_width,List.length_take,Nat.min_eq_left room]
  unfold pairing nativeCode
  rw [dot_correct _ width]
  apply congrArg EIGSiteChecks.toBool
  change CubicGauge.dot (E.symm p) (E.symm q) = _
  refine (QuarticNativeSecond.dot_split n (n+1) (E.symm p) (E.symm q)).trans ?_
  have first (a : QuarticLiteralDirection.Position x.2.1) :
      (splitCube n (n+1)) (E.symm a) = (a.1,(splitCube n 1).symm (a.2.1,oneCube.symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n 1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [QuarticFirstPolar.pairing,CubicGauge.dot,oneCube,add_assoc]
  rfl

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericDirectionsCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticEffectiveDirections
open QuarticCanonicalProfiles
open QuarticNumericField

theorem field_fit (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    fieldSize side ≤ fuel.length := Nat.lt_two_pow_self.le.trans room

theorem tokens_width (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    (fieldTokens fuel side).length = fieldWidth (dataWidth side) := by
  rw [fieldTokens,List.length_take,Nat.min_eq_left (field_fit fuel side room),field_width]

theorem correct_modulus (fuel : Word) (w : Word) {n : ℕ}
    (len : w.length=n) (positive : 0 < n) (room : 2^n ≤ fuel.length)
    (a b : Cube n) :
    QuarticNumericFieldOps.squarefree w (modulus fuel w) (vectorCode a) =
      vectorCode (QuarticBinaryField.wordBits (QuarticBinaryField.wordSquarefree (QuarticBinaryField.wordOfBits a))) ∧
    QuarticNumericFieldOps.polar w (modulus fuel w) (vectorCode a) (vectorCode b) =
      vectorCode (QuarticBinaryField.wordBits (QuarticBinaryField.wordPolar (QuarticBinaryField.wordOfBits a)
        (QuarticBinaryField.wordOfBits b))) := by
  subst n
  rw [modulus_correct fuel w positive room]
  have repr (x : Cube w.length) : pack (QuarticBinaryField.wordOfBits x) = vectorCode x := rfl
  have bits (x : QuarticBinaryField.Word w.length) : vectorCode (QuarticBinaryField.wordBits x) = pack x := by
    rw [← repr]
    congr 1
    funext i
    cases h : x i <;> simp [QuarticBinaryField.wordOfBits,QuarticBinaryField.wordBits,QuarticBinaryField.bitValue,h]
  constructor
  · rw [← repr a,QuarticNumericFieldOps.squarefree_correct,bits]
  · rw [← repr a,← repr b,QuarticNumericFieldOps.polar_correct,bits]

theorem padded_code (fuel : Word) {side : ℕ} (room : dataWidth side ≤ fuel.length)
    (a : QuarticLiteralDirection.Data side) :
    vectorCode (padded a) = vectorCode a := by
  unfold padded
  rw [← splice_correct _ room,splice,vectorCode_zero,mul_zero,zero_add]

theorem join_blocks (fuel : Word) (side : ℕ) (room : FieldRoom fuel side)
    (a b c : Cube (fieldWidth (dataWidth side))) :
    vectorCode ((QuarticNativeSecond.blocks (dataWidth side)).symm (a,b,c)) =
      splice fuel (fieldSize side) (vectorCode a) (splice fuel (fieldSize side) (vectorCode b) (vectorCode c)) := by
  have fit := field_fit fuel side room
  rw [field_width] at fit ⊢
  rw [splice_correct _ fit,splice_correct _ fit]
  rfl

theorem field_parameters (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    let w := fieldTokens fuel side
    w.length = fieldWidth (dataWidth side) ∧ 0 < fieldWidth (dataWidth side) ∧
      2^fieldWidth (dataWidth side) ≤ fuel.length := by
  have nz : 0 < fieldWidth (dataWidth side) := by unfold fieldWidth; omega
  refine ⟨tokens_width fuel side room,nz,?_⟩
  rw [← field_width]
  exact room

theorem field_twice_fit (fuel : Word) (side : ℕ) (room : FieldRoom fuel side) :
    2*fieldSize side ≤ fuel.length := by
  have powBound (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k =>
        rw [pow_succ]
        omega
  exact (powBound _).trans room

theorem input_exact (fuel : Word) (side : ℕ) (room : FieldRoom fuel side)
    (a : QuarticLiteralDirection.Data side) :
    inputNative (config fuel side) (vectorCode a) = vectorCode (QuarticEffectiveDirections.input a) := by
  let d := fieldSize side
  let w := fieldTokens fuel side
  let b := QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) 0 a
  have fit : d ≤ fuel.length := field_fit fuel side room
  have data : dataWidth side ≤ fuel.length := by
    have h := field_width side
    unfold fieldWidth at h
    omega
  have room2 : 2*d ≤ fuel.length := field_twice_fit fuel side room
  rcases field_parameters fuel side room with ⟨len,positive,large⟩
  have ⟨sq,polar⟩ := correct_modulus fuel w len positive large (padded a) (padded b)
  have values : (vectorCode (QuarticBinaryField.wordBits (QuarticBinaryField.wordSquarefree (QuarticBinaryField.wordOfBits (padded a)))) ^^^
      vectorCode (QuarticBinaryField.wordBits (QuarticBinaryField.wordPolar (QuarticBinaryField.wordOfBits (padded a))
        (QuarticBinaryField.wordOfBits (padded b))))) = vectorCode (QuarticBinaryField.wordBits (tailWord a)) := by
    rw [tailWord,← vectorCode_add]
    apply congrArg vectorCode
    funext i
    exact (QuarticBinaryField.bitValue_xor _ _).symm
  rw [padded_code fuel data a] at sq
  rw [padded_code fuel data a,padded_code fuel data b] at polar
  unfold inputNative config
  change splice fuel (2*d) (vectorCode a) (QuarticNumericFieldOps.squarefree w (modulus fuel w) (vectorCode a) ^^^
      QuarticNumericFieldOps.polar w (modulus fuel w) (vectorCode a)
        (QuarticNumericData.exclude fuel side 0 (vectorCode a))) = _
  have exclude := QuarticNumericDataCorrect.exclude_correct fuel data (0 : Group) a
  change QuarticNumericData.exclude fuel side 0 (vectorCode a) = vectorCode b at exclude
  rw [exclude]
  rw [sq,polar,values]
  unfold QuarticEffectiveDirections.input
  rw [join_blocks fuel side room,padded_code fuel data,vectorCode_zero]
  simp only [splice]
  change cap fuel (2*d)*_+_ = cap fuel d*(cap fuel d* _+0)+_
  rw [cap_eq _ fit,cap_eq _ room2,show 2*d=d+d by omega,pow_add]
  ring

theorem direction_exact (fuel : Word) (side : ℕ) (room : FieldRoom fuel side)
    (nativeRoom : Room (config fuel side)) (a : QuarticLiteralDirection.Data side) :
    direction (config fuel side) (vectorCode a) = nativeCode side (QuarticLiteralDirection.a a) := by
  have pack := assemble_exact (config fuel side) nativeRoom
    ((QuarticEffectiveDirections.input a,0,1) : QuarticLiteralDirection.Position side)
  change assemble (config fuel side) (vectorCode (QuarticEffectiveDirections.input a)) (vectorCode (0 : QuarticLiteralDirection.U side)) true =
    nativeCode side (QuarticEffectiveDirections.input a,0,1) at pack
  rw [QuarticLiteralDirection.a,← input_correct a,← pack]
  unfold direction
  rw [input_exact fuel side room a,vectorCode_zero]
  change vectorCode (QuarticEffectiveDirections.input a)+cap fuel (2*nativeSize side) =
    assemble (config fuel side) (vectorCode (QuarticEffectiveDirections.input a)) 0 true
  have fit := native_fit _ nativeRoom
  change firstWidth side ≤ fuel.length at fit
  have twice : 2*nativeSize side ≤ fuel.length := by
    change posWidth side ≤ fuel.length at nativeRoom
    rw [native_width]
    unfold posWidth positionWidth at nativeRoom
    omega
  let n := nativeSize side
  have single : n ≤ fuel.length := by change nativeSize side ≤ fuel.length; rw [native_width]; exact fit
  have twiceN : 2*n ≤ fuel.length := twice
  change vectorCode (QuarticEffectiveDirections.input a)+cap fuel (2*n) =
    splice fuel n (vectorCode (QuarticEffectiveDirections.input a)) (splice fuel n 0 1)
  simp only [splice,cap_eq _ single,cap_eq _ twiceN,mul_one,add_zero]
  rw [show 2*n=n+n by omega,pow_add]
  ring
end RSGPaper.QuarticNumericDirectionsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericSecondCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLayout
open QuarticNumericCoordinates
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticNumericField

private theorem fold_part (fuel : Word) (n : ℕ) (fit : 2*n ≤ fuel.length) (a b c : Cube n) :
    splice fuel n (vectorCode a) (splice fuel n (vectorCode b) (vectorCode c)) =
      2^(2*n)*vectorCode c+2^n*vectorCode b+vectorCode a := by
  have child : n ≤ fuel.length := by omega
  simp only [splice,cap_eq _ child]
  rw [show 2*n=n+n by omega,pow_add]
  ring

private theorem fieldUnits {n : ℕ} (w : Word) (len : w.length=n) (i : Fin n) :
    power w i.val = vectorCode (QuarticBinaryField.wordBits (QuarticBinaryField.unitWord i)) := by
  subst n
  rw [QuarticNumericFieldOps.unitCode w i]
  change _ = EIGBinaryAddress.number w.length (fun j => decide
    (QuarticBinaryField.wordBits (QuarticBinaryField.unitWord i) j = 1))
  unfold pack
  apply congrArg (EIGBinaryAddress.number w.length)
  funext j
  cases h : QuarticBinaryField.unitWord i j <;> simp [QuarticBinaryField.wordBits,QuarticBinaryField.bitValue,h]

attribute [local irreducible] vectorCode QuarticNativeSecond.blocks

theorem blocks_exact (fuel : Word) (s : ℕ) (room : FieldRoom fuel s) (u : QuarticLiteralDirection.U s) :
    let b := QuarticNativeSecond.blocks (dataWidth s) u
    let x := config fuel s
    block x 0 (vectorCode u) = vectorCode b.1 ∧
    block x 1 (vectorCode u) = vectorCode b.2.1 ∧ block x 2 (vectorCode u) = vectorCode b.2.2 := by
  let b := QuarticNativeSecond.blocks (dataWidth s) u
  let d := fieldSize s
  have fit : d ≤ fuel.length := field_fit fuel s room
  have twice : 2*d ≤ fuel.length := field_twice_fit fuel s room
  have h : d = fieldWidth (dataWidth s) := field_width s
  have joined : vectorCode u =
      splice fuel d (vectorCode b.1) (splice fuel d (vectorCode b.2.1) (vectorCode b.2.2)) := by
    have combine := join_blocks fuel s room b.1 b.2.1 b.2.2
    rw [show (QuarticNativeSecond.blocks (dataWidth s)).symm (b.1,b.2.1,b.2.2) = u
      from (QuarticNativeSecond.blocks _).symm_apply_apply u] at combine
    exact combine
  have raw : vectorCode u = 2^(2*d)*vectorCode b.2.2+2^d*vectorCode b.2.1+vectorCode b.1 := by
    rw [joined]
    rw [h] at twice ⊢
    exact fold_part fuel _ twice _ _ _
  have lowSmall : vectorCode b.1 < 2^d := by rw [h]; exact vectorCode_lt _
  have midSmall : vectorCode b.2.1 < 2^d := by rw [h]; exact vectorCode_lt _
  have hiSmall : vectorCode b.2.2 < 2^d := by rw [h]; exact vectorCode_lt _
  have small : 2^d*vectorCode b.2.1+vectorCode b.1 < 2^(2*d) := by
    rw [show 2*d=d+d by omega,pow_add]
    have scaled := Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt midSmall)
    rw [Nat.mul_succ] at scaled
    omega
  change (slice fuel (0*d) d (vectorCode u) = vectorCode b.1) ∧
    (slice fuel (1*d) d (vectorCode u) = vectorCode b.2.1) ∧
    (slice fuel (2*d) d (vectorCode u) = vectorCode b.2.2)
  simp only [slice,zero_mul,one_mul,cap_eq _ (Nat.zero_le _),cap_eq _ fit,cap_eq _ twice,pow_zero,Nat.div_one]
  change ((vectorCode u)%2^d = vectorCode b.1) ∧
    (((vectorCode u)/2^d)%2^d = vectorCode b.2.1) ∧ (((vectorCode u)/2^(2*d))%2^d = vectorCode b.2.2)
  have nested : vectorCode u = 2^d*(2^d*vectorCode b.2.2+vectorCode b.2.1)+vectorCode b.1 := by
    rw [raw,show 2*d=d+d by omega,pow_add]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [nested,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lowSmall]
  · rw [nested,Nat.mul_add_div (Nat.two_pow_pos d),Nat.div_eq_of_lt lowSmall,add_zero,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt midSmall]
  · rw [raw,add_assoc,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt small,add_zero,Nat.mod_eq_of_lt hiSmall]

attribute [local semireducible] vectorCode

theorem dual_exact (fuel : Word) (s : ℕ) (room : FieldRoom fuel s) (j a : Cube (fieldWidth (dataWidth s))) :
    dual (config fuel s) (vectorCode j) (vectorCode a) =
      vectorCode (QuarticEffectiveSecond.dualWord (fieldWidth (dataWidth s)) j a) := by
  let w := fieldTokens fuel s
  obtain ⟨len,positive,large⟩ := field_parameters fuel s room
  change OAI.MetricKMedian.Binary.Word.value ((indices w).map
    (dualBit (config fuel s) (vectorCode j) (vectorCode a))) = _
  unfold indices
  rw [len,index_map,pack_list]
  unfold pack vectorCode
  apply congrArg (EIGBinaryAddress.number _)
  funext i
  let u := QuarticBinaryField.wordBits (QuarticBinaryField.unitWord i)
  have code := fieldUnits w len i
  have polar := (correct_modulus fuel w len positive large j u).2
  change QuarticNumericPalette.dot w
    (QuarticNumericFieldOps.polar w (modulus fuel w) (ChartNumericInput.vectorCode j) (power w i.val))
    (ChartNumericInput.vectorCode a) = _
  rw [code,polar,dot_correct w len]
  have unit : QuarticBinaryField.wordOfBits u = QuarticBinaryField.unitWord i := by
    funext k
    cases h : QuarticBinaryField.unitWord i k <;> simp [u,QuarticBinaryField.wordOfBits,QuarticBinaryField.wordBits,QuarticBinaryField.bitValue,h]
  rw [unit]
  rfl

theorem second_profile_u (fuel : Word) (s : ℕ) (room : FieldRoom fuel s) (u : QuarticLiteralDirection.U s) :
    secondProfile (config fuel s) (vectorCode u) =
      vectorCode (QuarticEffectiveSecond.profile (dataWidth s) (u,0,0)).1 := by
  let b := QuarticNativeSecond.blocks (dataWidth s) u
  let w := fieldTokens fuel s
  obtain ⟨p,q,r⟩ := blocks_exact fuel s room u
  obtain ⟨len,positive,large⟩ := field_parameters fuel s room
  have bits := (correct_modulus fuel w len positive large b.1 b.1).1
  unfold secondProfile
  simp only [p,q,r]
  change splice fuel (fieldSize s) (dual (config fuel s) (vectorCode b.1) (vectorCode b.2.1))
    (QuarticNumericFieldOps.squarefree w (modulus fuel w) (vectorCode b.1) ^^^ vectorCode b.2.2) = _
  rw [dual_exact fuel s room,bits,← vectorCode_add]
  change _ = vectorCode ((QuarticNativeSecond.blocks (dataWidth s)).symm
    (QuarticEffectiveSecond.dualWord _ b.1 b.2.1,QuarticEffectiveSecond.secondWord _ b.1 b.2.2,0))
  rw [join_blocks fuel s room,vectorCode_zero]
  simp [QuarticEffectiveSecond.secondWord,splice]

end RSGPaper.QuarticNumericSecondCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericLocalForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericNativeCorrect
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericCoordinates
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticLiteralDirection (Data Position)

theorem position_fit (x : Config) (room : LabFits x) : Room x := by
  change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at room
  change posWidth x.2.1 ≤ x.1.length
  omega

theorem label_splice (x : Config) (fit : LabFits x)
    (u : Data x.2.1) (v w : Position x.2.1) :
    vectorCode (labelCube x.2.1 (u,v,w)) =
      splice x.1 (dataWidth x.2.1) (vectorCode u)
        (splice x.1 (posWidth x.2.1) (nativeCode x.2.1 v) (nativeCode x.2.1 w)) := by
  let n := posWidth x.2.1
  let lo : Cube n := (positionEquiv (firstWidth x.2.1)).symm v
  let hi : Cube n := (positionEquiv (firstWidth x.2.1)).symm w
  let tail := (splitCube n n).symm (lo,hi)
  have inner := splice_correct x.1 (position_fit x fit) lo hi
  have outer := splice_correct x.1 (data_fit x (position_fit x fit)) u tail
  calc
    vectorCode (labelCube x.2.1 (u,v,w)) = vectorCode ((splitCube (dataWidth x.2.1) (n+n)).symm (u,tail)) := rfl
    _ = splice x.1 (dataWidth x.2.1) (vectorCode u) (vectorCode tail) := outer.symm
    _ = _ := congrArg (splice x.1 (dataWidth x.2.1) (vectorCode u)) inner.symm

theorem first_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    firstMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,p,0)) := by
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,firstMask]
  simp [splice,QuarticNumericData.coreWidth]

theorem second_mask_exact (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    secondMask x (nativeCode x.2.1 p) = vectorCode (labelCube x.2.1 (0,0,p)) := by
  have dataRoom := data_fit x (position_fit x fit)
  have posRoom := position_fit x fit
  have combined : dataWidth x.2.1+posWidth x.2.1 ≤ x.1.length := by
    change dataWidth x.2.1+(posWidth x.2.1+posWidth x.2.1) ≤ x.1.length at fit
    omega
  have zero : nativeCode x.2.1 (0 : Position x.2.1) = 0 := by simp [nativeCode,vectorCode_zero]
  rw [label_splice x fit,vectorCode_zero,zero,secondMask,position_width]
  unfold QuarticNumericData.coreWidth splice
  simp only [cap_eq _ dataRoom,cap_eq _ posRoom,cap_eq _ combined,add_zero,pow_add,mul_assoc]

theorem native_dot (side : ℕ) (p q : Position side) :
    CubicGauge.dot ((positionEquiv (firstWidth side)).symm p) ((positionEquiv (firstWidth side)).symm q) =
      QuarticFirstPolar.pairing p q := by
  let n := firstWidth side
  let E := positionEquiv n
  change CubicGauge.dot (E.symm p) (E.symm q) = _
  refine (QuarticNativeSecond.dot_split n (n+1) (E.symm p) (E.symm q)).trans ?_
  have first (a : Position side) :
      (splitCube n (n+1)) (E.symm a) = (a.1,(splitCube n 1).symm (a.2.1,oneCube.symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n 1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [QuarticFirstPolar.pairing,CubicGauge.dot,oneCube,add_assoc]
  rfl

theorem label_dot (side : ℕ) (p q : Label side) :
    CubicGauge.dot (labelCube side p) (labelCube side q) =
      CubicGauge.dot p.1 q.1 + (QuarticFirstPolar.pairing p.2.1 q.2.1 + QuarticFirstPolar.pairing p.2.2 q.2.2) := by
  let d := dataWidth side
  let n := posWidth side
  have first (a : Label side) :
      (splitCube d (n+n)) (labelCube side a) =
        (a.1,(splitCube n n).symm
          ((positionEquiv (firstWidth side)).symm a.2.1,(positionEquiv (firstWidth side)).symm a.2.2)) :=
    LinearEquiv.apply_symm_apply _ _
  change CubicGauge.dot (labelCube side p) (labelCube side q) = _
  refine (QuarticNativeSecond.dot_split d (n+n) (labelCube side p) (labelCube side q)).trans ?_
  rw [first p,first q]
  simp only [Prod.fst,Prod.snd]
  rw [QuarticNativeSecond.dot_split n n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,native_dot,native_dot]

theorem first_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (firstMask x (nativeCode x.2.1 p)) (firstRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,p,0),first_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  simp only [Prod.fst,Prod.snd]
  have swap : QuarticFirstPolar.pairing y.2.1 p = QuarticFirstPolar.pairing p y.2.1 := by
    simp [QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]
  change _ = QuarticFirstPolar.pairing p y.2.1
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm] at swap ⊢

theorem second_form (x : Config) (fit : LabFits x) (p : Position x.2.1) :
    Coefficients x.2.1 (secondMask x (nativeCode x.2.1 p)) (secondRow (QuarticPrimaryLayout.pairingRow p)) := by
  refine ⟨(0,0,p),second_mask_exact x fit p,?_⟩
  intro y
  rw [label_dot]
  change CubicGauge.dot y.1 0 + (QuarticFirstPolar.pairing y.2.1 0+QuarticFirstPolar.pairing y.2.2 p) =
    QuarticFirstPolar.pairing p y.2.2
  simp [CubicGauge.dot,QuarticFirstPolar.pairing,QuarticFirstPolar.dot_swap,mul_comm]

end RSGPaper.QuarticNumericLocalForms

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

theorem position_cube_codes (n : ℕ) :
    (QuarticEffectiveSteps.cubes n).map vectorCode = List.range (2^n) := by
  unfold QuarticEffectiveSteps.cubes
  rw [List.map_ofFn,← finRange_vals,List.finRange,List.map_ofFn]
  exact congrArg List.ofFn (funext bitsAt_correct)

theorem native_points (x : Config) (room : 2^posWidth x.2.1 ≤ x.1.length) :
    points x = (nativePositions x.2.1).map (nativeCode x.2.1) := by
  have fits : posWidth x.2.1 ≤ x.1.length := Nat.lt_two_pow_self.le.trans room
  unfold points nativePositions
  rw [position_width,cap_eq _ fits,boundedRange_eq _ room,List.map_map]
  rw [← position_cube_codes (posWidth x.2.1)]
  apply List.map_congr_left
  intro p _
  change vectorCode p = vectorCode ((layout x.2.1).position.symm ((layout x.2.1).position p))
  rw [LinearEquiv.symm_apply_apply]

theorem position_axes (x : Config) (room : Room x) :
    axisIndices x = (List.finRange (posWidth x.2.1)).map Fin.val := by
  unfold axisIndices tokens
  rw [position_width,List.length_take,Nat.min_eq_left room,finRange_vals]

theorem pair_map {A B C : Type} (xs : List A) (f : A → B) (g : A → C)
    (rel : B → C → Prop) (good : ∀ a ∈ xs, rel (f a) (g a)) :
    List.Forall₂ rel (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (good a List.mem_cons_self) (ih (fun b hb => good b (List.mem_cons_of_mem _ hb)))

theorem pair_append {A B : Type} {p : A → B → Prop} {as bs : List A} {cs ds : List B}
    (front : List.Forall₂ p as cs) (back : List.Forall₂ p bs ds) : List.Forall₂ p (as++bs) (cs++ds) := by
  induction front with
  | nil => exact back
  | cons h _ ih => exact .cons h ih

theorem paired_flatMap {A B C D : Type} {p : A → B → Prop} {q : C → D → Prop}
    {as : List A} {bs : List B} (pairs : List.Forall₂ p as bs) (f : A → List C) (g : B → List D)
    (each : ∀ a b, p a b → List.Forall₂ q (f a) (g b)) :
    List.Forall₂ q (as.flatMap f) (bs.flatMap g) := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih => exact pair_append (each _ _ h) ih

end RSGPaper.QuarticNumericEnumerations

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericSecondCouplerCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericDirectionsCorrect
open QuarticNumericSecondCorrect
open QuarticNumericNative
open QuarticNumericCouplers
open QuarticNumericLocalForms
open QuarticNumericEnumerations
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardEntries
open QuarticGraphSteps (Channel)
open QuarticLiteralDirection (Data Position U)

theorem native_add (s : ℕ) (p q : Position s) :
    nativeCode s (p+q) = (nativeCode s p ^^^ nativeCode s q) := by
  unfold nativeCode
  rw [map_add,vectorCode_add]

theorem only_lower (x : Config) (room : Room x) (p : U x.2.1) :
    nativeCode x.2.1 (p,0,0) = vectorCode p := by
  have exact := assemble_exact x room ((p,0,0) : Position x.2.1)
  change assemble x (vectorCode p) (vectorCode (0 : U x.2.1)) false = _ at exact
  rw [← exact,assemble,vectorCode_zero]
  simp [QuarticNumericLayout.splice,Bool.toNat]

theorem from_profile_exact (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (room : Room (config fuel s))
    (p : Position s) :
    fromProfile (config fuel s) (nativeCode s p) =
      nativeCode s (QuarticEffectiveSecond.profile (dataWidth s) p) := by
  unfold fromProfile
  have lower := lower_exact (config fuel s) room p
  change QuarticNumericNative.lower (config fuel s) (nativeCode s p) = _ at lower
  let u : U s := p.1
  let y : U s := (QuarticEffectiveSecond.profile (dataWidth s) (u,0,0)).1
  calc
    _ = secondProfile (config fuel s) (vectorCode u) :=
      congrArg (secondProfile (config fuel s)) lower
    _ = vectorCode y := second_profile_u fuel s field u
    _ = nativeCode s (y,0,0) := (only_lower (config fuel s) room y).symm
    _ = _ := rfl

theorem swap_exact (x : Config) (room : Room x) (p : Position x.2.1) :
    swapClear x (nativeCode x.2.1 p) = nativeCode x.2.1 (QuarticGuardRows.swapClear p) := by
  unfold swapClear
  rw [upper_exact x room,lower_exact x room]
  exact assemble_exact x room ((p.2.1,p.1,0) : Position x.2.1)

theorem slope_exact (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (room : Room (config fuel s)) (a b : Position s) :
    secondSlope (config fuel s) (nativeCode s a) (nativeCode s b) =
      nativeCode s (QuarticEffectiveSecond.polarAt (dataWidth s) a b) := by
  unfold secondSlope
  rw [← native_add,from_profile_exact fuel s field room,from_profile_exact fuel s field room,
    from_profile_exact fuel s field room,← native_add,← native_add]
  apply congrArg (nativeCode s)
  change QuarticEffectiveSecond.profile (dataWidth s) (a+b) + QuarticEffectiveSecond.profile (dataWidth s) a +
    QuarticEffectiveSecond.profile (dataWidth s) b =
      QuarticEffectiveSecond.profile (dataWidth s) (b+a) + QuarticEffectiveSecond.profile (dataWidth s) b +
        QuarticEffectiveSecond.profile (dataWidth s) a
  rw [add_comm a b]
  abel

def coefficients (s : ℕ) (row : Position s →ₗ[Bit] Bit) : Pos (posWidth s) :=
  fun i => row ((layout s).position (EIGLinearSystem.basis i))

theorem coefficients_read (s : ℕ) (row : Position s →ₗ[Bit] Bit) (a : Position s) :
    QuarticFirstPolar.pairing ((layout s).position (coefficients s row)) a = row a := by
  rw [← native_dot s]
  change CubicGauge.dot ((layout s).position.symm ((layout s).position (coefficients s row))) ((layout s).position.symm a) = _
  rw [LinearEquiv.symm_apply_apply]
  let composed := row.comp (layout s).position.toLinearMap
  have bases := EIGLinearSystem.apply_basis composed ((layout s).position.symm a)
  change row ((layout s).position ((layout s).position.symm a)) =
    ∑ i, coefficients s row i * ((layout s).position.symm a) i at bases
  rw [LinearEquiv.apply_symm_apply] at bases
  exact bases.symm

theorem row_coefficients (fuel : Word) (s : ℕ) (field : FieldRoom fuel s) (room : Room (config fuel s))
    (u : Data s) (p : Position s) :
    secondCoupler (config fuel s) (nativeCode s (QuarticLiteralDirection.a u)) (nativeCode s p) =
      vectorCode (coefficients s (QuarticEffectiveSecond.coupler s u (QuarticPrimaryLayout.pairingRow p))) := by
  let x := config fuel s
  unfold secondCoupler
  rw [position_axes x room,EIGNumericRuntime.finRange_vals,QuarticNumericField.index_map,QuarticNumericField.pack_list]
  unfold QuarticNumericField.pack vectorCode
  apply congrArg (EIGBinaryAddress.number _)
  funext i
  unfold secondCoefficient
  have bit : unit x i.val = nativeCode s ((layout s).position (EIGLinearSystem.basis i)) := by
    rw [unit_exact x room i]
    unfold nativeCode
    exact congrArg ChartNumericInput.vectorCode ((layout s).position.symm_apply_apply _).symm
  rw [bit]
  let b : Position s := (layout s).position (EIGLinearSystem.basis i)
  have sw : swapClear (config fuel s) (nativeCode s b) =
      nativeCode s (QuarticGuardRows.swapClear b) := swap_exact x room b
  change pairing (config fuel s) (nativeCode s p)
    (secondSlope (config fuel s) (nativeCode s (QuarticLiteralDirection.a u))
      (swapClear (config fuel s) (nativeCode s b))) = _
  rw [sw,slope_exact fuel s field room]
  have read : pairing (config fuel s) (nativeCode s p)
      (nativeCode s (QuarticEffectiveSecond.polarAt (dataWidth s) (QuarticLiteralDirection.a u)
        (QuarticGuardRows.swapClear b))) =
      EIGSiteChecks.toBool (QuarticFirstPolar.pairing p
        (QuarticEffectiveSecond.polarAt (dataWidth s) (QuarticLiteralDirection.a u)
          (QuarticGuardRows.swapClear b))) := pairing_exact x room p _
  rw [read]
  unfold coefficients QuarticEffectiveSecond.coupler QuarticGuardRows.explicitRow
  rw [QuarticEffectiveDirections.input_correct]
  rfl

end RSGPaper.QuarticNumericSecondCouplerCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericLocalFormSums

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticNumericLocalForms

private theorem sum_exists {A : Type} [AddCommMonoid A] [Module Bit A] {n : ℕ}
    (coord : A →ₗ[Bit] Cube n) {a b : ℕ} {f g : A →ₗ[Bit] Bit}
    (left : ∃ p, a=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p)=f x)
    (right : ∃ p, b=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p)=g x) :
    ∃ p, (a ^^^ b)=vectorCode (coord p) ∧ ∀ x, CubicGauge.dot (coord x) (coord p) = (f+g) x := by
  obtain ⟨p,rfl,rp⟩ := left
  obtain ⟨q,rfl,rq⟩ := right
  refine ⟨p+q,?_ ,?_⟩
  · rw [map_add,vectorCode_add]
  · intro x
    rw [map_add,QuarticFirstPolar.dot_right_add,rp,rq,LinearMap.add_apply]

theorem coefficients_add {s a b : ℕ} {f g : Label s →ₗ[Bit] Bit}
    (left : Coefficients s a f) (right : Coefficients s b g) :
    Coefficients s (a ^^^ b) (f+g) :=
  sum_exists ((labelEquiv (dataWidth s) (firstWidth s)).symm.toLinearMap) left right

end RSGPaper.QuarticNumericLocalFormSums

end

section

set_option autoImplicit false
set_option maxHeartbeats 2250000

namespace RSGPaper.QuarticNumericClauseRowsCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericLocalForms
open QuarticNumericLocalFormSums
open QuarticNumericEnumerations
open QuarticNumericLocalRows
open QuarticNumericCouplers
open QuarticNumericGuards
open QuarticNumericClauseInput
open QuarticNumericSecondCouplerCorrect
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticEffectiveLinearForms
open QuarticGuardTable
open QuarticNumericSATCorrect
open QuarticGraphSteps (Channel)
open QuarticNumericSAT (RawGuardClause)
open QuarticLiteralDirection (Data Position)

theorem native_position_code (s : ℕ) (p : Pos (posWidth s)) :
    nativeCode s ((layout s).position p) = vectorCode p := by
  unfold nativeCode
  exact congrArg vectorCode ((layout s).position.symm_apply_apply p)

theorem native_row (s : ℕ) (p : Pos (posWidth s)) :
    fromCoefficients (layout s).position.symm p =
      QuarticPrimaryLayout.pairingRow ((layout s).position p) := by
  apply DFunLike.ext
  intro q
  change CubicGauge.dotLinear p ((layout s).position.symm q) = _
  rw [CubicGauge.dotLinear_read]
  exact (congrArg (fun z => CubicGauge.dot z ((layout s).position.symm q))
    ((layout s).position.symm_apply_apply p).symm).trans (native_dot s _ _)

theorem first_coefficients (x : Config) (fit : LabFits x) (row : Position x.2.1 →ₗ[Bit] Bit) :
    Coefficients x.2.1 (firstMask x (vectorCode (coefficients x.2.1 row))) (firstRow row) := by
  have reading : QuarticPrimaryLayout.pairingRow ((layout x.2.1).position (coefficients x.2.1 row)) = row := by
    apply DFunLike.ext
    exact coefficients_read x.2.1 row
  have packed := first_form x fit ((layout x.2.1).position (coefficients x.2.1 row))
  rw [native_position_code,reading] at packed
  exact packed

theorem attach_map {A B : Type} (f : A → B) (xs : List A) :
    (xs.map f).attach =
      xs.attach.map (fun a => ⟨f a.val,List.mem_map_of_mem a.property⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Subtype.ext
    simp

theorem quadratic_list_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (fit : LabFits (config fuel s)) (room : 2^posWidth s ≤ fuel.length) (positive : 0 < s)
    (data : List RawGuardClause) (valid : ∀ c ∈ data, ValidClause s c)
    (ops : QuarticEffectiveGuards.Operations s) (j : Channel) :
    List.Forall₂ EncodesEntry (data.flatMap (quadraticRows (config fuel s) j.val))
      (QuarticGuardClauseEntries.quadratic (data.map (QuarticNumericSATCorrect.decode s)) j false
        ops.direction ops.direction_correct ops.secondCouple ops.secondCouple_correct) := by
  let x := config fuel s
  let cs := data.map (QuarticNumericSATCorrect.decode s)
  have native := position_fit x fit
  unfold QuarticGuardClauseEntries.quadratic
  rw [dif_pos rfl,attach_map,List.flatMap_map]
  conv_lhs => rw [← List.attach_map_subtype_val data,List.flatMap_map]
  apply paired_flatMap (p := fun a b : {c // c ∈ data} => a=b)
  · have pairs : ∀ (xs : List {c // c ∈ data}), List.Forall₂ Eq xs xs := by
      intro xs
      induction xs with
      | nil => exact .nil
      | cons a tail ih => exact .cons rfl ih
    exact pairs _
  · intro a b eq
    subst b
    let u := clauseInput (QuarticNumericSATCorrect.decode s a.val j)
    have channel := channelInput_exact x (data_fit x native) positive a.val (valid _ a.property) j
    have dir : direction x (channelInput x j.val a.val).2 = nativeCode s (QuarticLiteralDirection.a u) :=
      (congrArg (fun z : Bool × ℕ => direction x z.2) channel).trans
        (direction_exact fuel s field native u)
    unfold quadraticRows positionForms enumerate
    rw [native_points x room]
    unfold nativePositions
    simp only [List.map_map,Function.comp_def]
    apply pair_map
    intro p _
    let q : Position s := (layout s).position p
    let L := QuarticPrimaryLayout.pairingRow q
    have form : fromCoefficients (layout s).position.symm p = L := native_row s p
    have couple : ops.secondCouple u L = QuarticEffectiveSecond.coupler s u L :=
      congrFun (congrFun (ops.secondCouple_correct.trans (QuarticEffectiveSecond.coupler_correct s).symm) u) L
    have packed := row_coefficients fuel s field native u q
    refine ⟨?_,?_,rfl⟩
    · change direction x (channelInput x j.val a.val).2 = nativeCode s (ops.direction u)
      rw [ops.direction_correct]
      exact dir
    · change Coefficients s (secondMask x (nativeCode s q) ^^^
        firstMask x (secondCoupler x (direction x (channelInput x j.val a.val).2) (nativeCode s q)))
        (secondRow (fromCoefficients (layout s).position.symm p) +
          firstRow (ops.secondCouple u (fromCoefficients (layout s).position.symm p)))
      rw [form,couple,dir,packed]
      exact coefficients_add (second_form x fit q) (first_coefficients x fit _)

end RSGPaper.QuarticNumericClauseRowsCorrect

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        0 < s →
          ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
            (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
              ∀ (ops : RSGPaper.QuarticEffectiveGuards.Operations s) (j : RSGPaper.QuarticGraphSteps.Channel),
                List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                  (List.flatMap
                    (RSGPaper.QuarticNumericGuards.quadraticRows (RSGPaper.QuarticNumericDirections.config fuel s) ↑j)
                    data)
                  (RSGPaper.QuarticGuardClauseEntries.quadratic
                    (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j Bool.false ops.direction
                    ops.direction_correct ops.secondCouple ops.secondCouple_correct) := by
  exact RSGPaper.QuarticNumericClauseRowsCorrect.quadratic_list_proved
#print axioms solution
