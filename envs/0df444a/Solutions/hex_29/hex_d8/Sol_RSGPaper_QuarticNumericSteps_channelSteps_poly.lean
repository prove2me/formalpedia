-- Prove2me | solution 1 for RSGPaper.QuarticNumericSteps.channelSteps_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:06:04.008893+00:00
-- url     : https://prove2.me/submissions/f18aab7a-65b2-4abd-bdc3-09e37756b43b

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_14.hex_35.Thm_RSGPaper_QuarticNumericSteps_channelPlan_poly
import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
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

namespace RSGPaper.EIGLinearRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGSATParser (list_all_poly)
open QMCNumericRuntime
open Polynomial

@[fun_prop] theorem xor_poly : Poly (fun x : Bool × Bool => (x.1 ^^ x.2)) := by
  have program : Poly (fun x : Bool × Bool => (x.1 || x.2) && !(x.1 && x.2)) := by fun_prop
  exact ⟨program.program.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

def addFast (x : Word × Word) : Word :=
  (x.1.zip x.2).map (fun p => p.1 ^^ p.2) ++ (x.1.drop x.2.length ++ x.2.drop x.1.length)

theorem addFast_correct (a b : Word) : addFast (a, b) = addRows a b := by
  induction a generalizing b with
  | nil => simp [addFast, addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addFast, addRows]
    | cons y b =>
      have h := ih b
      simp [addFast, addRows, ← h]

@[fun_prop] theorem addRows_poly : Poly (fun x : Word × Word => addRows x.1 x.2) := by
  have zipped : Poly (fun x : Word × Word => x.1.zip x.2) := Poly.list_zip
  have both : Poly (fun x : Word × Word => (x.1.zip x.2).map (fun p => p.1 ^^ p.2)) :=
    Poly.list_map (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (xor_poly.comp Poly.snd) zipped
  have left : Poly (fun x : Word × Word => x.1.drop x.2.length) :=
    parser_drop_poly.comp (Poly.fst.pair (Poly.list_length.comp Poly.snd))
  have right : Poly (fun x : Word × Word => x.2.drop x.1.length) :=
    parser_drop_poly.comp (Poly.snd.pair (Poly.list_length.comp Poly.fst))
  have fast : Poly addFast := Poly.list_append.comp (both.pair (Poly.list_append.comp (left.pair right)))
  exact ⟨fast.program.congr _ (fun ⟨a, b⟩ => addFast_correct a b)⟩

end RSGPaper.EIGLinearRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

@[fun_prop] theorem div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

@[fun_prop] theorem mod_poly : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem div_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := div_poly.comp (ha.pair hb)

@[fun_prop] theorem mod_comp {A : Type} [Coding A] {a b : A → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := mod_poly.comp (ha.pair hb)

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem powerOfTwo_poly : Poly powerOfTwo := by
  have zeros : Poly (fun xs : List Bool => xs.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  exact bits_value_poly.comp (Poly.list_append.comp (zeros.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])))

@[fun_prop] theorem boundedRange_poly : Poly (fun x : List Bool × ℕ => boundedRange x.1 x.2) :=
  parser_take_poly.comp ((Poly.list_indices.comp Poly.fst).pair Poly.snd)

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

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound := toNat_le_one b
        omega
      rw [divided, ih i]
      rfl

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

@[fun_prop] theorem testBit_poly : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  let p := Poly.list_getD_comp false (RSGPaper.VIGSATParser.bits_poly.comp Poly.fst) Poly.snd
  exact ⟨p.program.congr _ (fun x => (testBit_bits x.1 x.2).symm)⟩

@[fun_prop] theorem testBit_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => (a c).testBit (b c)) := testBit_poly.comp (ha.pair hb)

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

@[fun_prop] theorem xorNat_poly : Poly (fun x : ℕ × ℕ => (x.1 ^^^ x.2)) := by
  have bits := RSGPaper.VIGSATParser.bits_poly
  have compute := bits_value_poly.comp (EIGLinearRuntime.addRows_poly.comp ((bits.comp Poly.fst).pair (bits.comp Poly.snd)))
  exact ⟨compute.program.congr _ (fun x => xor_value x.1 x.2)⟩

@[fun_prop] theorem xorNat_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x ^^^ b x) := xorNat_poly.comp (ha.pair hb)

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

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

@[fun_prop] theorem xorSum_poly : Poly xorSum := by
  let fold := EIGLinearRuntime.xor_poly.program.listFoldLinear false 0 (by
    intro b a
    change (encodeBool (b ^^ a)).length ≤ (encodeBool b).length
    cases a <;> cases b <;> decide)
  let initial := (PolyProgram.identity (encodeList encodeBool)).fanout
    (PolyProgram.constant (encodeList encodeBool) encodeBool false)
  exact ⟨initial.comp fold⟩

end RSGPaper.EIGRawCoefficients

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

@[fun_prop] theorem cap_poly : Poly (fun x : Word × ℕ => cap x.1 x.2) :=
  powerOfTwo_poly.comp parser_take_poly

@[fun_prop] theorem cap_comp {A : Type} [Coding A] {fuel : A → Word} {n : A → ℕ}
    (hf : Poly fuel) (hn : Poly n) : Poly (fun x => cap (fuel x) (n x)) := cap_poly.comp (hf.pair hn)

@[fun_prop] theorem labWidthRaw_poly : Poly labWidthRaw := by
  change Poly (fun side => labWidth side)
  simp only [labWidth,labelWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth]
  fun_prop

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericData

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericField
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem coreWidth_poly : Poly coreWidth := by unfold coreWidth dataWidth; fun_prop

@[fun_prop] theorem widthTokens_poly : Poly (fun x : Word × ℕ => widthTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (coreWidth_poly.comp Poly.snd))

end RSGPaper.QuarticNumericData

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

@[fun_prop] theorem slice_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    slice x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold slice
  fun_prop

@[fun_prop] theorem slice_comp {A : Type} [Coding A] {fuel : A → Word} {first width code : A → ℕ}
    (hF : Poly fuel) (hI : Poly first) (hW : Poly width) (hC : Poly code) :
    Poly (fun x => slice (fuel x) (first x) (width x) (code x)) :=
  slice_poly.comp (hF.pair (hI.pair (hW.pair hC)))

@[fun_prop] theorem splice_poly : Poly (fun x : Word × ℕ × ℕ × ℕ =>
    splice x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold splice
  fun_prop

@[fun_prop] theorem splice_comp {A : Type} [Coding A] {fuel : A → Word} {width low upper : A → ℕ}
    (hF : Poly fuel) (hW : Poly width) (hL : Poly low) (hU : Poly upper) :
    Poly (fun x => splice (fuel x) (width x) (low x) (upper x)) :=
  splice_poly.comp (hF.pair (hW.pair (hL.pair hU)))

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericProfile

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticProfileMatrix
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem factorStart_poly : Poly (fun x : ℕ × ℕ => factorStart x.1 x.2) := by
  unfold factorStart
  fun_prop

end RSGPaper.QuarticNumericProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericPalette

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericProfile
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly boolEq_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem dot_poly : Poly (fun x : Word × ℕ × ℕ => dot x.1 x.2.1 x.2.2) := by
  unfold dot
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : Word × ℕ × ℕ) i => x.2.1.testBit i && x.2.2.testBit i)
    (by fun_prop) (Poly.list_indices.comp Poly.fst))

end RSGPaper.QuarticNumericPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericDirections

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericField
open QuarticNumericData
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem fieldSize_poly : Poly fieldSize := by unfold fieldSize; fun_prop

@[fun_prop] theorem nativeSize_poly : Poly nativeSize := by unfold nativeSize; fun_prop

def quadInput (x : Config) (p : ℕ) : ℕ := slice x.1 0 (nativeSize x.2.1) p

@[fun_prop] theorem quadInput_poly : Poly (fun z : Config × ℕ => quadInput z.1 z.2) := by
  unfold quadInput
  exact slice_comp (Poly.fst.comp Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) (by fun_prop) Poly.snd

end RSGPaper.QuarticNumericDirections

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticNumericNative

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericData
open QuarticNumericDirections
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem positionSize_poly : Poly positionSize := by unfold positionSize; fun_prop

@[fun_prop] theorem nativeTokens_poly : Poly nativeTokens :=
  parser_take_poly.comp (Poly.fst.pair (nativeSize_poly.comp (Poly.fst.comp Poly.snd)))

@[fun_prop] theorem unit_poly : Poly (fun x : Config × ℕ => unit x.1 x.2) :=
  cap_comp (Poly.fst.comp Poly.fst) Poly.snd

@[fun_prop] theorem lower_poly : Poly (fun x : Config × ℕ => lower x.1 x.2) := quadInput_poly

@[fun_prop] theorem upper_poly : Poly (fun x : Config × ℕ => upper x.1 x.2) := by
  unfold upper
  have k : Poly (fun x : Config × ℕ => nativeSize x.1.2.1) := by fun_prop
  exact slice_comp (Poly.fst.comp Poly.fst) k k Poly.snd

@[fun_prop] theorem high_poly : Poly (fun x : Config × ℕ => high x.1 x.2) := by
  unfold high
  exact testBit_comp Poly.snd (by fun_prop)

@[fun_prop] theorem dotNative_poly : Poly (fun x : Config × ℕ × ℕ => dotNative x.1 x.2.1 x.2.2) :=
  dot_poly.comp ((nativeTokens_poly.comp Poly.fst).pair Poly.snd)

attribute [local irreducible] assemble lower upper high masked dotNative select profilePart

end RSGPaper.QuarticNumericNative

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericLocalRows

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericData
open QuarticNumericDirections
open QuarticNumericNative
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

attribute [local irreducible] firstProfile secondProfile pairing lower assemble polar

@[fun_prop] theorem points_poly : Poly points := by
  unfold points
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst (by fun_prop)))

@[fun_prop] theorem dataIndices_poly : Poly dataIndices :=
  Poly.list_indices.comp (widthTokens_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd)))

@[fun_prop] theorem firstMask_poly : Poly (fun x : Config × ℕ => firstMask x.1 x.2) := by
  unfold firstMask
  exact splice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (Automatic.Poly.const 0) Poly.snd

@[fun_prop] theorem secondMask_poly : Poly (fun x : Config × ℕ => secondMask x.1 x.2) := by
  unfold secondMask
  exact splice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (Automatic.Poly.const 0) Poly.snd

end RSGPaper.QuarticNumericLocalRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericSteps

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericData
open QuarticNumericCouplers
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticNumericLayout
open QuarticNumericSAT (RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

attribute [local irreducible] splice firstMask secondMask unit high lower upper dotNative
attribute [local irreducible] QuarticNumericGuards.allEntries QuarticNumericGuards.channelInput direction

@[fun_prop] theorem shiftInto_poly : Poly (fun x : Config × ℕ × ℕ × ℕ =>
    shiftInto x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold shiftInto
  have args : Poly (fun x : Config × ℕ × ℕ × ℕ => (x.2.1,x.2.2.1)) := by fun_prop
  exact splice_comp (Poly.fst.comp Poly.fst) (factorStart_poly.comp args) (Automatic.Poly.const 0)
    (Poly.snd.comp (Poly.snd.comp Poly.snd))

@[fun_prop] theorem posAt_poly : Poly (fun x : Config × ℕ × ℕ => posAt x.1 x.2.1 x.2.2) := by
  unfold posAt
  exact shiftInto_poly.comp (Poly.fst.pair ((positionSize_poly.comp (Poly.fst.comp
    (Poly.snd.comp Poly.fst))).pair Poly.snd))

@[fun_prop] theorem labAt_poly : Poly (fun x : Config × ℕ × ℕ => labAt x.1 x.2.1 x.2.2) := by
  unfold labAt
  exact shiftInto_poly.comp (Poly.fst.pair ((labWidthRaw_poly.comp (Poly.fst.comp
    (Poly.snd.comp Poly.fst))).pair Poly.snd))

attribute [local irreducible] posAt labAt

@[fun_prop] theorem comparisonPos_poly : Poly (fun x : Config × ℕ × ℕ => comparisonPos x.1 x.2.1 x.2.2) := by
  unfold comparisonPos
  let A := Config × ℕ × ℕ
  have p {f : A → ℕ} (h : Poly f) : Poly (fun x : A => posAt x.1 (f x) x.2.2) :=
    posAt_poly.comp (Poly.fst.pair (h.pair (Poly.snd.comp Poly.snd)))
  have marker : Poly (fun x : A => posAt x.1 14 1) :=
    posAt_poly.comp (Poly.fst.pair (Automatic.Poly.const (14,1)))
  exact xorNat_comp (xorNat_comp (p (by (try dsimp [A]); fun_prop)) (p (by (try dsimp [A]); fun_prop))) marker

@[fun_prop] theorem comparisonMask_poly :
    Poly (fun x : Config × ℕ × ℕ => comparisonMask x.1 x.2.1 x.2.2) := by
  unfold comparisonMask
  let A := Config × ℕ × ℕ
  have p {f : A → ℕ} (h : Poly f) : Poly (fun x : A => labAt x.1 (f x) x.2.2) :=
    labAt_poly.comp (Poly.fst.pair (h.pair (Poly.snd.comp Poly.snd)))
  exact xorNat_comp (p (by (try dsimp [A]); fun_prop)) (p (by (try dsimp [A]); fun_prop))

attribute [local irreducible] comparisonMask

@[fun_prop] theorem comparisonRows_poly : Poly (fun x : Config × ℕ × ℕ => comparisonRows x.1 x.2.1 x.2.2) := by
  unfold comparisonRows
  let A := Config × ℕ × ℕ
  have f : Poly (fun x : A => x.1) := Poly.fst
  have j : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have a : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have emit {g : A → ℕ} (h : Poly g) : Poly (fun x : A => comparisonMask x.1 x.2.1 (g x)) :=
    comparisonMask_poly.comp (f.pair (j.pair h))
  have i : Poly (fun x : A × ℕ => unit x.1.1 x.2) :=
    unit_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
  have chosen := Poly.list_filter (f := fun (x : A) k => decide (x.2.2=unit x.1 k))
    (Poly.nat_eq_comp (a.comp Poly.fst) i) (dataIndices_poly.comp f)
  have rows := Poly.list_map (f := fun (x : A) k => comparisonMask x.1 x.2.1 (unit x.1 k))
    (comparisonMask_poly.comp ((f.comp Poly.fst).pair ((j.comp Poly.fst).pair i))) chosen
  exact Poly.list_cons.comp ((emit (firstMask_poly.comp (f.pair a))).pair
    (Poly.list_cons.comp ((emit (secondMask_poly.comp (f.pair a))).pair rows)))

@[fun_prop] theorem guardPosition_poly : Poly (fun x : Config × ℕ × ℕ => guardPosition x.1 x.2.1 x.2.2) := by
  unfold guardPosition
  let A := Config × ℕ × ℕ
  have base : Poly (fun x : A => posAt x.1 14 1) := posAt_poly.comp (Poly.fst.pair (Automatic.Poly.const (14,1)))
  have parity : Poly (fun x : A => posAt x.1 15 1) := posAt_poly.comp (Poly.fst.pair (Automatic.Poly.const (15,1)))
  have hh : Poly (fun x : A => high x.1 x.2.2) := high_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))
  exact xorNat_comp (xorNat_comp posAt_poly base) (Poly.ite hh parity (Automatic.Poly.const 0))

@[fun_prop] theorem guardMask_poly : Poly (fun x : Config × ℕ × Entry => guardMask x.1 x.2.1 x.2.2) := by
  unfold guardMask
  let A := Config × ℕ × Entry
  have f : Poly (fun x : A => x.1) := Poly.fst
  have mask : Poly (fun x : A => x.2.2.2.1) := Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.snd))
  have flag : Poly (fun x : A => x.2.2.2.2) := Poly.snd.comp (Poly.snd.comp (Poly.snd.comp Poly.snd))
  have marker := labAt_poly.comp (f.pair (Automatic.Poly.const (14,1)))
  exact xorNat_comp (labAt_poly.comp (f.pair ((Poly.fst.comp Poly.snd).pair mask)))
    (Poly.ite flag marker (Automatic.Poly.const 0))

@[fun_prop] theorem guardRows_poly : Poly (fun x : Config × ℕ × ℕ × List Entry =>
    guardRows x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold guardRows
  let A := Config × ℕ × ℕ × List Entry
  have candidates : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have picked := Poly.list_filter (f := fun (x : A) (e : Entry) => decide (e.1=x.2.2.1))
    (by (try dsimp [A]); fun_prop) candidates
  exact Poly.list_map (f := fun (x : A) (e : Entry) => guardMask x.1 x.2.1 e)
    (guardMask_poly.comp (g := fun x : A × Entry => (x.1.1,x.1.2.1,x.2)) (by (try dsimp [A]); fun_prop)) picked

@[fun_prop] theorem geometry_poly : Poly (fun x : Config × ℕ => geometry x.1 x.2) := by
  unfold geometry
  exact Poly.bool_and.comp (high_poly.pair (dotNative_poly.comp (Poly.fst.pair (lower_poly.pair upper_poly))))

attribute [local irreducible] geometry comparisonPos comparisonRows guardPosition guardRows

@[fun_prop] theorem atPosition_poly : Poly (fun x : ChannelPlan × ℕ => atPosition x.1 x.2) := by
  unfold atPosition
  let A := ChannelPlan × ℕ
  have cfg : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have j : Poly (fun x : A => x.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have first : Poly (fun x : A => 2*x.1.2.1) := Poly.nat_mul.comp ((Automatic.Poly.const 2).pair j)
  have second : Poly (fun x : A => 2*x.1.2.1+1) := Poly.nat_add.comp (first.pair (Automatic.Poly.const 1))
  have insert {f : A → ℕ} (h : Poly f) : Poly (fun x : A => (posAt x.1.1 (f x) x.2, ([] : List ℕ))) :=
    (posAt_poly.comp (cfg.pair (h.pair Poly.snd))).pair (Automatic.Poly.const [])
  have prim := Poly.list_cons.comp ((insert first).pair (Poly.list_cons.comp ((insert second).pair (Automatic.Poly.const []))))
  have compare := comparisonPos_poly.comp (cfg.pair (j.pair Poly.snd))
  have compareRows := comparisonRows_poly.comp (cfg.pair (j.pair Poly.snd))
  have guard {f : A → ℕ} {r : A → List Entry} (fPoly : Poly f) (rPoly : Poly r) :
      Poly (fun x : A => (guardPosition x.1.1 (f x) x.2,guardRows x.1.1 (f x) x.2 (r x))) :=
    (guardPosition_poly.comp (cfg.pair (fPoly.pair Poly.snd))).pair
      (guardRows_poly.comp (cfg.pair (fPoly.pair (Poly.snd.pair rPoly))))
  have rows1 : Poly (fun x : A => x.1.2.2.1) := Poly.fst.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))
  have rows2 : Poly (fun x : A => x.1.2.2.2) := Poly.snd.comp (Poly.snd.comp (Poly.snd.comp Poly.fst))
  have extra := Poly.list_cons.comp ((compare.pair compareRows).pair (Poly.list_cons.comp ((guard first rows1).pair
    (Poly.list_cons.comp ((guard second rows2).pair (Automatic.Poly.const []))))))
  exact Poly.list_append.comp ((Poly.ite (geometry_poly.comp (cfg.pair Poly.snd)) prim (Automatic.Poly.const [])).pair
    (Poly.ite_prop (Poly.nat_eq_comp Poly.snd (Automatic.Poly.const 0)) (Automatic.Poly.const []) extra))

attribute [local irreducible] atPosition

@[fun_prop] theorem channelSteps_poly_proved : Poly (fun x : Plan × ℕ => channelSteps x.1 x.2) := by
  unfold channelSteps
  exact Poly.list_flatMap (f := fun (x : Plan × ℕ) a => atPosition (channelPlan x.1 x.2) a)
    (atPosition_poly.comp ((channelPlan_poly.comp Poly.fst).pair Poly.snd))
    (points_poly.comp (Poly.fst.comp channelPlan_poly))

attribute [local irreducible] clausePart

attribute [local irreducible] channelSteps clauseStep binarySteps

end RSGPaper.QuarticNumericSteps

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly fun (x : RSGPaper.QuarticNumericSteps.Plan × ℕ) =>
  RSGPaper.QuarticNumericSteps.channelSteps x.1 x.2 := by
  exact RSGPaper.QuarticNumericSteps.channelSteps_poly_proved
#print axioms solution
