-- Prove2me | solution 1 for RSGPaper.QuarticNumericSteps.channelPlan_poly
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:02:54.336153+00:00
-- url     : https://prove2.me/submissions/86212d5f-4c8e-4f7b-816d-f504ba829b5e

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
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
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField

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
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition
open RSGPaper.VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

end RSGPaper.VIGNumericVertices

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGNumericVertices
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
set_option maxHeartbeats 1650000

namespace RSGPaper.ColorRemovalNumeric

open RSGRecognition
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericBits
open VIGSATParser (list_all_poly)

@[fun_prop] theorem absent_poly : Poly (fun x : ℕ × List ℕ => absent x.1 x.2) := by
  have eq : Poly (fun x : (ℕ × List ℕ) × ℕ => !decide (x.1.1 = x.2)) :=
    Poly.bool_not.comp (Poly.nat_eq_comp (Poly.fst.comp Poly.fst) Poly.snd)
  exact list_all_poly eq Poly.snd

variable {t : ℕ}

end RSGPaper.ColorRemovalNumeric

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

@[fun_prop] theorem indices_poly : Poly indices := Poly.list_indices

@[fun_prop] theorem bits_poly : Poly (fun x : Width × ℕ => bits x.1 x.2) := by
  unfold bits
  exact Poly.list_map (f := fun (x : Width × ℕ) i => x.2.testBit i)
    (by fun_prop) (indices_poly.comp Poly.fst)

@[fun_prop] theorem multiplyBit_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold multiplyBit
  apply xorSum_poly.comp
  apply Poly.list_map
  · apply xorSum_poly.comp
    apply Poly.list_map <;> fun_prop
  · fun_prop

@[fun_prop] theorem doubleWidth_poly : Poly doubleWidth := by unfold doubleWidth; fun_prop

@[fun_prop] theorem product_poly : Poly (fun x : Width × ℕ × ℕ => product x.1 x.2.1 x.2.2) := by
  unfold product
  apply bits_value_poly.comp
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => multiplyBit x.1 x.2.1 x.2.2 i)
  · exact multiplyBit_poly.comp (g := fun x : (Width × ℕ × ℕ) × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by fun_prop)
  · fun_prop

@[fun_prop] theorem power_poly : Poly (fun x : Width × ℕ => power x.1 x.2) := by
  unfold power
  exact powerOfTwo_poly.comp parser_take_poly

attribute [local irreducible] product monic

end RSGPaper.QuarticNumericField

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
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericChart

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open QuarticCompilerSizes
open QuarticNumericLayout
open ChartNumericInput
open QuarticVertexNumbers
open QuarticUncoloredChart
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem boolCode_poly : Poly Bool.toNat := by
  exact ⟨(Poly.ite Poly.identity (OAI.MetricKMedian.Binary.Automatic.Poly.const 1) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)).program.congr _
    (fun b => by cases b <;> rfl)⟩

end RSGPaper.QuarticNumericChart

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

@[fun_prop] theorem read_poly : Poly (fun x : Word × ℕ => read x.1 x.2) := Poly.list_getD false

@[fun_prop] theorem read_comp {A : Type} [Coding A] {xs : A → Word} {i : A → ℕ}
    (hxs : Poly xs) (hi : Poly i) : Poly (fun a => read (xs a) (i a)) := read_poly.comp (hxs.pair hi)

@[fun_prop] theorem toggle_poly : Poly (fun x : Word × Toggle => toggle x.1 x.2.1 x.2.2) := by
  unfold toggle
  apply Poly.list_map (f := fun (x : Word × Toggle) k =>
      if k=x.2.1 then read x.1 k ^^ x.2.2 else read x.1 k)
  · apply Poly.ite_prop
    · fun_prop
    · exact EIGLinearRuntime.xor_poly.comp (g := fun x : (Word × Toggle) × ℕ =>
        (read x.1.1 x.2,x.1.2.2)) (by fun_prop)
    · fun_prop
  · exact indices_poly.comp Poly.fst

theorem toggle_length (xs : Word) (i : ℕ) (bit : Bool) : (toggle xs i bit).length = xs.length := by
  simp [toggle,indices]

private theorem encoded_length (xs : Word) : (encodeList encodeBool xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [EncodedList.cons_length,ih,List.length_cons]
    change 2*1+1+3*xs.length = 3*(xs.length+1)
    omega

@[fun_prop] theorem toggleAll_poly : Poly (fun x : Word × List Toggle => toggleAll x.1 x.2) := by
  let step := toggle_poly.program.listFoldLinear ((0,false) : Toggle) 0 (by
    intro x y
    change (encodeList encodeBool (toggle x y.1 y.2)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,toggle_length]
    simp)
  exact ⟨((PolyProgram.snd (enc : Word → Word) (enc : List Toggle → Word)).fanout
    (PolyProgram.fst (enc : Word → Word) (enc : List Toggle → Word))).comp step⟩

theorem toggleAll_length (xs : Word) (steps : List Toggle) : (toggleAll xs steps).length = xs.length := by
  induction steps generalizing xs with
  | nil => rfl
  | cons s steps ih =>
    change (toggleAll (toggle xs s.1 s.2) steps).length = _
    rw [ih,toggle_length]

@[fun_prop] theorem shiftSteps_poly :
    Poly (fun x : Width × ℕ × ℕ => shiftSteps x.1 x.2.1 x.2.2) := by
  unfold shiftSteps
  apply Poly.list_map (f := fun (x : Width × ℕ × ℕ) i => (x.2.2-x.1.length+i,x.2.1.testBit i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem pass_poly : Poly (fun x : Word × Step => pass x.1 x.2) := by
  unfold pass
  apply Poly.ite
  · fun_prop
  · have toggleHead : Poly (fun x : Word × Step => toggle x.1 x.2.2.2 true) :=
      toggle_poly.comp (g := fun x : Word × Step => (x.1,x.2.2.2,true)) (by fun_prop)
    exact toggleAll_poly.comp (toggleHead.pair (shiftSteps_poly.comp Poly.snd))
  · exact Poly.fst

theorem pass_length (xs : Word) (step : Step) : (pass xs step).length = xs.length := by
  rcases step with ⟨width,lower,degree⟩
  unfold pass
  dsimp only
  split
  · rw [toggleAll_length,toggle_length]
  · rfl

@[fun_prop] theorem reductionSteps_poly : Poly (fun x : Width × ℕ => reductionSteps x.1 x.2) := by
  unfold reductionSteps
  apply Poly.list_map (f := fun (x : Width × ℕ) i => (x.1,x.2,2*x.1.length-1-i))
  · fun_prop
  · exact indices_poly.comp Poly.fst

@[fun_prop] theorem reduce_poly : Poly (fun x : Width × ℕ × Word => reduce x.1 x.2.1 x.2.2) := by
  let step := pass_poly.program.listFoldLinear (([],0,0) : Step) 0 (by
    intro x y
    change (encodeList encodeBool (pass x y)).length ≤ (encodeList encodeBool x).length + _
    rw [encoded_length,encoded_length,pass_length]
    simp)
  have prep : Poly (fun x : Width × ℕ × Word => (reductionSteps x.1 x.2.1,x.2.2)) :=
    (reductionSteps_poly.comp (g := fun x : Width × ℕ × Word => (x.1,x.2.1)) (by fun_prop)).pair
      (Poly.snd.comp Poly.snd)
  exact ⟨prep.program.comp step⟩

@[fun_prop] theorem multiplyMod_poly : Poly (fun x : Width × ℕ × ℕ × ℕ =>
    multiplyMod x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let columns (x : Width × ℕ × ℕ × ℕ) := bits (doubleWidth x.1) (product x.1 x.2.2.1 x.2.2.2)
  have columnsPoly : Poly columns := bits_poly.comp
    ((doubleWidth_poly.comp Poly.fst).pair
      (product_poly.comp (g := fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.2.1,x.2.2.2)) (by fun_prop)))
  have scratch : Poly (fun x : Width × ℕ × ℕ × ℕ => (x.1,x.2.1,columns x)) :=
    Poly.fst.pair ((Poly.fst.comp Poly.snd).pair columnsPoly)
  have length : Poly (fun x : Width × ℕ × ℕ × ℕ => x.1.length) :=
    Poly.list_length.comp Poly.fst
  exact bits_value_poly.comp (parser_take_poly.comp ((reduce_poly.comp scratch).pair length))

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

abbrev FieldInput := Width × ℕ × ℕ

@[fun_prop] theorem cube_poly : Poly (fun x : FieldInput => cube x.1 x.2.1 x.2.2) := by
  unfold cube
  have square : Poly (fun x : FieldInput => multiplyMod x.1 x.2.1 x.2.2 x.2.2) :=
    multiplyMod_poly.comp (g := fun x : FieldInput => (x.1,x.2.1,x.2.2,x.2.2)) (by fun_prop)
  exact multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair (square.pair (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem polar_poly : Poly (fun x : Width × ℕ × ℕ × ℕ => polar x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold polar
  let A := Width × ℕ × ℕ × ℕ
  have squareA : Poly (fun x : A => multiplyMod x.1 x.2.1 x.2.2.1 x.2.2.1) :=
    multiplyMod_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.1,x.2.2.1)) (by (try dsimp [A]); fun_prop)
  have squareB : Poly (fun x : A => multiplyMod x.1 x.2.1 x.2.2.2 x.2.2.2) :=
    multiplyMod_poly.comp (g := fun x : A => (x.1,x.2.1,x.2.2.2,x.2.2.2)) (by (try dsimp [A]); fun_prop)
  have left := multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair
    (squareA.pair (Poly.snd.comp (Poly.snd.comp Poly.snd)))))
  have right := multiplyMod_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.snd)).pair squareB)))
  exact xorNat_comp left right

private theorem xor_size (a b : ℕ) : (a ^^^ b).bits.length ≤ a.bits.length+b.bits.length := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  apply Nat.xor_lt_two_pow
  · exact Nat.size_le.mp (Nat.le_add_right (Nat.size a) (Nat.size b))
  · exact Nat.size_le.mp (Nat.le_add_left (Nat.size b) (Nat.size a))

@[fun_prop] theorem xorCodes_poly : Poly xorCodes := by
  let step := xorNat_poly.program.listFoldLinear 0 1 (by
    intro a b
    change (a ^^^ b).bits.length ≤ a.bits.length+1*(2*b.bits.length+1)
    have size := xor_size a b
    omega)
  exact ⟨(Poly.identity.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)).program.comp step⟩

@[fun_prop] theorem squarefree_poly : Poly (fun x : FieldInput => squarefree x.1 x.2.1 x.2.2) := by
  unfold squarefree
  have row : Poly (fun x : FieldInput × ℕ =>
      if x.1.2.2.testBit x.2 then cube x.1.1 x.1.2.1 (power x.1.1 x.2) else 0) := by
    have unit : Poly (fun x : FieldInput × ℕ => power x.1.1 x.2) :=
      power_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
    have cubed := cube_poly.comp ((Poly.fst.comp Poly.fst).pair
      ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair unit))
    exact Poly.ite (testBit_comp (Poly.snd.comp (Poly.snd.comp Poly.fst)) Poly.snd) cubed
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
  exact xorNat_comp cube_poly (xorCodes_poly.comp (Poly.list_map (f := fun (x : FieldInput) i =>
    if x.2.2.testBit i then cube x.1 x.2.1 (power x.1 i) else 0) row (indices_poly.comp Poly.fst)))

end RSGPaper.QuarticNumericFieldOps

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

@[fun_prop] theorem firstGroup_poly : Poly firstGroup :=
  Poly.fst.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem secondGroup_poly : Poly secondGroup :=
  Poly.snd.comp (Poly.list_getD_comp (0,1) (Automatic.Poly.const pairEnds) Poly.identity)

@[fun_prop] theorem group_poly : Poly (fun x : ℕ × ℕ => group x.1 x.2) := by
  unfold group
  fun_prop

@[fun_prop] theorem isReal_poly : Poly (fun x : ℕ × ℕ => isReal x.1 x.2) := by unfold isReal; fun_prop

@[fun_prop] theorem coreWidth_poly : Poly coreWidth := by unfold coreWidth dataWidth; fun_prop

@[fun_prop] theorem widthTokens_poly : Poly (fun x : Word × ℕ => widthTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (coreWidth_poly.comp Poly.snd))

@[fun_prop] theorem digit_poly : Poly (fun x : ℕ × ℕ × ℕ => digit x.1 x.2.1 x.2.2) := by unfold digit; fun_prop

@[fun_prop] theorem literalBit_poly :
    Poly (fun x : ℕ × ℕ × Bool × ℕ => literalBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold literalBit; fun_prop

@[fun_prop] theorem literal_poly : Poly (fun x : Word × ℕ × ℕ × Bool => literal x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold literal
  let S := Word × ℕ × ℕ × Bool
  have input : Poly (fun x : S => widthTokens x.1 x.2.1) :=
    widthTokens_poly.comp (g := fun x : S => (x.1,x.2.1)) (by dsimp [S]; fun_prop)
  have values : Poly (fun x : S × ℕ => literalBit x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
    literalBit_poly.comp (g := fun x : S × ℕ => (x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) (by dsimp [S]; fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : S) i => literalBit x.2.1 x.2.2.1 x.2.2.2 i)
    values (indices_poly.comp input))

@[fun_prop] theorem excludeBit_poly :
    Poly (fun x : ℕ × ℕ × ℕ × ℕ => excludeBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold excludeBit
  have grp : Poly (fun x : ℕ × ℕ × ℕ × ℕ => group x.1 x.2.2.2) :=
    group_poly.comp (g := fun x : ℕ × ℕ × ℕ × ℕ => (x.1,x.2.2.2)) (by fun_prop)
  exact Poly.bool_and.comp ((Poly.bool_not.comp (Poly.nat_eq_comp grp (Poly.fst.comp Poly.snd))).pair
    (testBit_comp (Poly.fst.comp (Poly.snd.comp Poly.snd)) (Poly.snd.comp (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem exclude_poly : Poly (fun x : Word × ℕ × ℕ × ℕ => exclude x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold exclude
  let S := Word × ℕ × ℕ × ℕ
  have input : Poly (fun x : S => widthTokens x.1 x.2.1) :=
    widthTokens_poly.comp (g := fun x : S => (x.1,x.2.1)) (by dsimp [S]; fun_prop)
  have values : Poly (fun x : S × ℕ => excludeBit x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
    excludeBit_poly.comp (g := fun x : S × ℕ => (x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) (by dsimp [S]; fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : S) i => excludeBit x.2.1 x.2.2.1 x.2.2.2 i)
    values (indices_poly.comp input))

end RSGPaper.QuarticNumericData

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

@[fun_prop] theorem fieldTokens_poly : Poly (fun x : Word × ℕ => fieldTokens x.1 x.2) :=
  parser_take_poly.comp (Poly.fst.pair (fieldSize_poly.comp Poly.snd))

@[fun_prop] theorem inputNative_poly : Poly (fun x : Config × ℕ => inputNative x.1 x.2) := by
  unfold inputNative
  let A := Config × ℕ
  have width : Poly (fun x : A => fieldTokens x.1.1 x.1.2.1) :=
    fieldTokens_poly.comp (g := fun x : A => (x.1.1,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have removed : Poly (fun x : A => exclude x.1.1 x.1.2.1 0 x.2) :=
    exclude_poly.comp (g := fun x : A => (x.1.1,x.1.2.1,0,x.2)) (by (try dsimp [A]); fun_prop)
  have modCode : Poly (fun x : A => x.1.2.2) := by (try dsimp [A]); fun_prop
  have a := QuarticNumericFieldOps.squarefree_poly.comp (width.pair (modCode.pair Poly.snd))
  have b := QuarticNumericFieldOps.polar_poly.comp (width.pair (modCode.pair (Poly.snd.pair removed)))
  exact splice_comp (Poly.fst.comp Poly.fst) (by (try dsimp [A]); fun_prop) Poly.snd (xorNat_comp a b)

@[fun_prop] theorem direction_poly : Poly (fun x : Config × ℕ => direction x.1 x.2) := by
  unfold direction
  have basePower : Poly (fun x : Config × ℕ => cap x.1.1 (2*nativeSize x.1.2.1)) :=
    cap_comp (Poly.fst.comp Poly.fst) (by fun_prop)
  exact Poly.nat_add.comp (inputNative_poly.pair basePower)

def quadInput (x : Config) (p : ℕ) : ℕ := slice x.1 0 (nativeSize x.2.1) p

@[fun_prop] theorem quadInput_poly : Poly (fun z : Config × ℕ => quadInput z.1 z.2) := by
  unfold quadInput
  exact slice_comp (Poly.fst.comp Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) (by fun_prop) Poly.snd

@[fun_prop] theorem block_poly : Poly (fun x : Config × ℕ × ℕ => block x.1 x.2.1 x.2.2) := by
  unfold block
  exact slice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (by fun_prop) (Poly.snd.comp Poly.snd)

@[fun_prop] theorem dualBit_poly : Poly (fun x : Config × ℕ × ℕ × ℕ => dualBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold dualBit
  let A := Config × ℕ × ℕ × ℕ
  have w : Poly (fun x : A => fieldTokens x.1.1 x.1.2.1) :=
    fieldTokens_poly.comp (g := fun x : A => (x.1.1,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have one := power_poly.comp (w.pair (Poly.snd.comp (Poly.snd.comp Poly.snd)))
  have mul := QuarticNumericFieldOps.polar_poly.comp
    (w.pair ((Poly.snd.comp (Poly.snd.comp Poly.fst)).pair ((Poly.fst.comp Poly.snd).pair one)))
  exact dot_poly.comp (w.pair (mul.pair (Poly.fst.comp (Poly.snd.comp Poly.snd))))

@[fun_prop] theorem dual_poly : Poly (fun x : Config × ℕ × ℕ => dual x.1 x.2.1 x.2.2) := by
  unfold dual
  let A := Config × ℕ × ℕ
  have w : Poly (fun x : A => fieldTokens x.1.1 x.1.2.1) :=
    fieldTokens_poly.comp (g := fun x : A => (x.1.1,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have term : Poly (fun x : A × ℕ => dualBit x.1.1 x.1.2.1 x.1.2.2 x.2) :=
    dualBit_poly.comp (g := fun x : A × ℕ => (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by (try dsimp [A]); fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : A) i => dualBit x.1 x.2.1 x.2.2 i)
    term (indices_poly.comp w))

@[fun_prop] theorem secondProfile_poly : Poly (fun x : Config × ℕ => secondProfile x.1 x.2) := by
  unfold secondProfile
  let A := Config × ℕ
  have read (k : ℕ) : Poly (fun z : A => block z.1 k z.2) :=
    block_poly.comp (Poly.fst.pair ((OAI.MetricKMedian.Binary.Automatic.Poly.const k).pair Poly.snd))
  have w : Poly (fun x : A => fieldTokens x.1.1 x.1.2.1) :=
    fieldTokens_poly.comp (g := fun x : A => (x.1.1,x.1.2.1)) (by (try dsimp [A]); fun_prop)
  have dualCode := dual_poly.comp (Poly.fst.pair ((read 0).pair (read 1)))
  have sq := QuarticNumericFieldOps.squarefree_poly.comp
    (w.pair ((Poly.snd.comp (Poly.snd.comp Poly.fst)).pair (read 0)))
  exact splice_comp (Poly.fst.comp Poly.fst) (by (try dsimp [A]); fun_prop) dualCode (xorNat_comp sq (read 2))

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

@[fun_prop] theorem tokens_poly : Poly tokens :=
  parser_take_poly.comp (Poly.fst.pair (positionSize_poly.comp (Poly.fst.comp Poly.snd)))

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

@[fun_prop] theorem assemble_poly : Poly (fun x : Config × ℕ × ℕ × Bool =>
    assemble x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold assemble
  let A := Config × ℕ × ℕ × Bool
  have d : Poly (fun x : A => nativeSize x.1.2.1) := by (try dsimp [A]); fun_prop
  have f : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have hi : Poly (fun x : A => x.2.2.2.toNat) :=
    QuarticNumericChart.boolCode_poly.comp (Poly.snd.comp (Poly.snd.comp Poly.snd))
  exact splice_comp f d (Poly.fst.comp Poly.snd)
    (splice_comp f d (Poly.fst.comp (Poly.snd.comp Poly.snd)) hi)

@[fun_prop] theorem dotNative_poly : Poly (fun x : Config × ℕ × ℕ => dotNative x.1 x.2.1 x.2.2) :=
  dot_poly.comp ((nativeTokens_poly.comp Poly.fst).pair Poly.snd)

@[fun_prop] theorem pairing_poly : Poly (fun x : Config × ℕ × ℕ => pairing x.1 x.2.1 x.2.2) :=
  dot_poly.comp ((tokens_poly.comp Poly.fst).pair Poly.snd)

@[fun_prop] theorem dataPart_poly : Poly (fun x : Config × ℕ => dataPart x.1 x.2) :=
  slice_comp (Poly.fst.comp Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
    (coreWidth_poly.comp (Poly.fst.comp (Poly.snd.comp Poly.fst))) Poly.snd

@[fun_prop] theorem masked_poly : Poly (fun x : Config × ℕ => masked x.1 x.2) := by
  unfold masked
  have removed := exclude_poly.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair ((OAI.MetricKMedian.Binary.Automatic.Poly.const 0).pair dataPart_poly)))
  exact xorNat_comp dataPart_poly removed

@[fun_prop] theorem select_poly : Poly (fun x : Bool × ℕ => select x.1 x.2) :=
  Poly.ite Poly.fst Poly.snd (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)

@[fun_prop] theorem profilePart_poly : Poly (fun x : Config × Bool × ℕ => profilePart x.1 x.2.1 x.2.2) := by
  unfold profilePart
  have maskInput : Poly (fun x : Config × Bool × ℕ => (x.1,x.2.2)) :=
    Poly.fst.pair (Poly.snd.comp Poly.snd)
  exact xorNat_comp (select_poly.comp Poly.snd) (masked_poly.comp maskInput)

attribute [local irreducible] assemble lower upper high masked dotNative select profilePart

theorem firstProfile_poly : Poly (fun x : Config × ℕ => firstProfile x.1 x.2) := by
  have low : Poly (fun x : Config × ℕ => profilePart x.1 (high x.1 x.2) (upper x.1 x.2)) :=
    profilePart_poly.comp (Poly.fst.pair (high_poly.pair upper_poly))
  have up : Poly (fun x : Config × ℕ => profilePart x.1 (high x.1 x.2) (lower x.1 x.2)) :=
    profilePart_poly.comp (Poly.fst.pair (high_poly.pair lower_poly))
  have bit : Poly (fun x : Config × ℕ => dotNative x.1 (lower x.1 x.2) (upper x.1 x.2)) :=
    dotNative_poly.comp (Poly.fst.pair (lower_poly.pair upper_poly))
  have args : Poly (fun x : Config × ℕ =>
      (x.1,profilePart x.1 (high x.1 x.2) (upper x.1 x.2),
        profilePart x.1 (high x.1 x.2) (lower x.1 x.2),dotNative x.1 (lower x.1 x.2) (upper x.1 x.2))) :=
    Poly.fst.pair (low.pair (up.pair bit))
  exact assemble_poly.comp args

theorem polar_poly : Poly (fun x : Config × ℕ × ℕ => polar x.1 x.2.1 x.2.2) := by
  unfold polar
  let A := Config × ℕ × ℕ
  have left : Poly (fun x : A => (x.1,x.2.1)) := Poly.fst.pair (Poly.fst.comp Poly.snd)
  have right : Poly (fun x : A => (x.1,x.2.2)) := Poly.fst.pair (Poly.snd.comp Poly.snd)
  have hp := high_poly.comp left
  have hq := high_poly.comp right
  have part (coord : Config × ℕ → ℕ) (h : Poly coord) :
      Poly (fun x : A => select (high x.1 x.2.1) (coord (x.1,x.2.2)) ^^^
        select (high x.1 x.2.2) (coord (x.1,x.2.1))) :=
    xorNat_comp (select_poly.comp (hp.pair (h.comp right))) (select_poly.comp (hq.pair (h.comp left)))
  have lowP := lower_poly.comp left
  have lowQ := lower_poly.comp right
  have upP := upper_poly.comp left
  have upQ := upper_poly.comp right
  have h := EIGLinearRuntime.xor_poly.comp ((dotNative_poly.comp (Poly.fst.pair (lowP.pair upQ))).pair
    (dotNative_poly.comp (Poly.fst.pair (lowQ.pair upP))))
  exact assemble_poly.comp (Poly.fst.pair ((part (fun x => upper x.1 x.2) upper_poly).pair ((part (fun x => lower x.1 x.2) lower_poly).pair h)))
end RSGPaper.QuarticNumericNative

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericModel

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericField
open QuarticNumericData
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem contains_poly : Poly (fun x : List ℕ × ℕ => contains x.1 x.2) := by
  unfold contains
  exact Poly.bool_not.comp (ColorRemovalNumeric.absent_poly.comp (Poly.snd.pair Poly.fst))

@[fun_prop] theorem subset_poly : Poly (fun x : List ℕ × List ℕ => subset x.1 x.2) := by
  unfold subset
  exact list_all_poly (p := fun (x : List ℕ × List ℕ) i => contains x.2 i)
    (contains_poly.comp ((Poly.snd.comp Poly.fst).pair Poly.snd)) Poly.fst

@[fun_prop] theorem equalSupport_poly : Poly (fun x : List ℕ × List ℕ => equalSupport x.1 x.2) := by
  unfold equalSupport
  exact Poly.bool_and.comp (subset_poly.pair (subset_poly.comp (Poly.snd.pair Poly.fst)))

@[fun_prop] theorem coefficientAt_poly : Poly (fun x : Model × List ℕ => coefficientAt x.1 x.2) := by
  unfold coefficientAt
  let A := (Model × List ℕ) × Monomial
  have value : Poly (fun x : A => equalSupport x.2.1 x.1.2 && x.2.2) :=
    Poly.bool_and.comp ((equalSupport_poly.comp ((Poly.fst.comp Poly.snd).pair
      (Poly.snd.comp Poly.fst))).pair (Poly.snd.comp Poly.snd))
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : Model × List ℕ) (r : Monomial) =>
    equalSupport r.1 x.2 && r.2) value Poly.fst)

@[fun_prop] theorem derivativeTerm_poly :
    Poly (fun x : Monomial × ℕ × ℕ => derivativeTerm x.1 x.2.1 x.2.2) := by
  unfold derivativeTerm
  let A := Monomial × ℕ × ℕ
  have test : Poly (fun x : A × ℕ => decide (x.2=x.1.2.1) || x.1.2.2.testBit x.2) := by (try dsimp [A]); fun_prop
  have check := list_all_poly (p := fun (x : A) j => decide (j=x.2.1) || x.2.2.testBit j)
    test (Poly.fst.comp Poly.fst)
  have contains : Poly (fun x : A => contains x.1.1 x.2.1) :=
    contains_poly.comp ((Poly.fst.comp Poly.fst).pair (Poly.fst.comp Poly.snd))
  exact Poly.bool_and.comp ((Poly.bool_and.comp ((Poly.snd.comp Poly.fst).pair contains)).pair check)

@[fun_prop] theorem gradientBit_poly : Poly (fun x : Model × ℕ × ℕ => gradientBit x.1 x.2.1 x.2.2) := by
  unfold gradientBit
  have term : Poly (fun x : (Model × ℕ × ℕ) × Monomial => derivativeTerm x.2 x.1.2.1 x.1.2.2) :=
    derivativeTerm_poly.comp (Poly.snd.pair (Poly.snd.comp Poly.fst))
  exact xorSum_poly.comp (Poly.list_map (f := fun (x : Model × ℕ × ℕ) t => derivativeTerm t x.2.1 x.2.2)
    term Poly.fst)

@[fun_prop] theorem gradient_poly : Poly (fun x : Word × Model × ℕ => gradient x.1 x.2.1 x.2.2) := by
  unfold gradient
  have bit : Poly (fun x : (Word × Model × ℕ) × ℕ => gradientBit x.1.2.1 x.2 x.1.2.2) :=
    gradientBit_poly.comp (g := fun x : (Word × Model × ℕ) × ℕ => (x.1.2.1,x.2,x.1.2.2)) (by fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : Word × Model × ℕ) i => gradientBit x.2.1 i x.2.2)
    bit (indices_poly.comp Poly.fst))

@[fun_prop] theorem tensor_poly : Poly (fun x : Word × Model × ℕ × ℕ × ℕ =>
    tensor x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold tensor
  let A := Word × Model × ℕ × ℕ × ℕ
  have grad {q : A → ℕ} (hq : Poly q) : Poly (fun x : A => gradient x.1 x.2.1 (q x)) :=
    gradient_poly.comp (Poly.fst.pair ((Poly.fst.comp Poly.snd).pair hq))
  have z := grad (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
  have a : Poly (fun x : A => x.2.2.1) := by (try dsimp [A]); fun_prop
  have b : Poly (fun x : A => x.2.2.2.1) := by (try dsimp [A]); fun_prop
  have c : Poly (fun x : A => x.2.2.2.2) := by (try dsimp [A]); fun_prop
  exact xorNat_comp (xorNat_comp (xorNat_comp (xorNat_comp z (grad a)) (grad b)) (grad c))
    (xorNat_comp (xorNat_comp
      (xorNat_comp (grad (xorNat_comp a b)) (grad (xorNat_comp a c))) (grad (xorNat_comp b c)))
      (grad (xorNat_comp (xorNat_comp a b) c)))

end RSGPaper.QuarticNumericModel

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

@[fun_prop] theorem dataCubes_poly : Poly dataCubes := by
  unfold dataCubes
  exact boundedRange_poly.comp (Poly.fst.pair (cap_comp Poly.fst (by fun_prop)))

@[fun_prop] theorem axisIndices_poly : Poly axisIndices := Poly.list_indices.comp tokens_poly

@[fun_prop] theorem nativeIndices_poly : Poly nativeIndices := Poly.list_indices.comp nativeTokens_poly

@[fun_prop] theorem dataIndices_poly : Poly dataIndices :=
  Poly.list_indices.comp (widthTokens_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd)))

@[fun_prop] theorem firstMask_poly : Poly (fun x : Config × ℕ => firstMask x.1 x.2) := by
  unfold firstMask
  exact splice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (Automatic.Poly.const 0) Poly.snd

@[fun_prop] theorem secondMask_poly : Poly (fun x : Config × ℕ => secondMask x.1 x.2) := by
  unfold secondMask
  exact splice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (Automatic.Poly.const 0) Poly.snd

@[fun_prop] theorem firstScalar_poly : Poly (fun x : Config × ℕ => firstScalar x.1 x.2) := by
  unfold firstScalar
  exact Poly.snd.pair (firstMask_poly.pair (pairing_poly.comp (Poly.fst.pair (Poly.snd.pair firstProfile_poly))))

@[fun_prop] theorem secondScalar_poly : Poly (fun x : Config × ℕ => secondScalar x.1 x.2) := by
  unfold secondScalar
  have profile := secondProfile_poly.comp (Poly.fst.pair lower_poly)
  exact Poly.snd.pair (secondMask_poly.pair (pairing_poly.comp (Poly.fst.pair (Poly.snd.pair profile))))

@[fun_prop] theorem firstUnitAllowed_poly : Poly (fun x : Config × ℕ × ℕ => firstUnitAllowed x.1 x.2.1 x.2.2) := by
  unfold firstUnitAllowed
  let A := (Config × ℕ × ℕ) × ℕ
  have cfg : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have i : Poly (fun x : A => x.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have j : Poly (fun x : A => x.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have input := unit_poly.comp (cfg.pair i)
  have effect := polar_poly.comp (cfg.pair (input.pair Poly.snd))
  exact VIGSATParser.list_all_poly (p := fun (x : Config × ℕ × ℕ) p =>
    !((polar x.1 (unit x.1 x.2.1) p).testBit x.2.2))
    (Poly.bool_not.comp (testBit_comp effect j)) (points_poly.comp Poly.fst)

@[fun_prop] theorem firstUnit_poly : Poly (fun x : Config × ℕ × ℕ => firstUnit x.1 x.2.1 x.2.2) := by
  unfold firstUnit
  have p : Poly (fun x : Config × ℕ × ℕ => unit x.1 x.2.1) :=
    unit_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))
  have j : Poly (fun x : Config × ℕ × ℕ => x.2.2) := Poly.snd.comp Poly.snd
  have coeff := unit_poly.comp (Poly.fst.pair j)
  have scalar := testBit_comp (firstProfile_poly.comp (Poly.fst.pair p)) j
  exact p.pair ((firstMask_poly.comp (Poly.fst.pair coeff)).pair scalar)

@[fun_prop] theorem firstPair_poly : Poly (fun x : Config × ℕ × ℕ => firstPair x.1 x.2.1 x.2.2) := by
  unfold firstPair
  let A := Config × ℕ × ℕ
  have p := xorNat_comp (unit_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd)))
    (unit_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd)))
  have form : Poly (fun x : A => splice x.1.1 (nativeSize x.1.2.1) 0 (unit x.1 x.2.1 ^^^ unit x.1 x.2.2)) :=
    splice_comp (Poly.fst.comp Poly.fst) (by (try dsimp [A]); fun_prop) (Automatic.Poly.const 0) p
  have scalar := pairing_poly.comp (Poly.fst.pair (form.pair (firstProfile_poly.comp (Poly.fst.pair p))))
  exact p.pair ((firstMask_poly.comp (Poly.fst.pair form)).pair scalar)

@[fun_prop] theorem secondAllowed_poly : Poly (fun x : Config × ℕ => secondAllowed x.1 x.2) := by
  unfold secondAllowed
  exact Poly.nat_eq_comp (slice_comp (Poly.fst.comp Poly.fst) (Automatic.Poly.const 0) (by fun_prop) Poly.snd)
    (Automatic.Poly.const 0)

@[fun_prop] theorem secondUnit_poly : Poly (fun x : Config × ℕ × ℕ => secondUnit x.1 x.2.1 x.2.2) := by
  unfold secondUnit
  exact (unit_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))).pair
    ((secondMask_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))).pair (Automatic.Poly.const false))

@[fun_prop] theorem singleData_poly : Poly (fun x : Config × ℕ × ℕ => singleData x.1 x.2.1 x.2.2) := by
  unfold singleData
  exact (Poly.fst.comp Poly.snd).pair
    ((unit_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))).pair (Automatic.Poly.const false))

@[fun_prop] theorem withinGroup_poly : Poly (fun x : Config × ℕ × ℕ => withinGroup x.1 x.2.1 x.2.2) := by
  unfold withinGroup
  exact singleData_poly.comp (Poly.fst.pair
    ((unit_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))).pair (Poly.fst.comp Poly.snd)))

@[fun_prop] theorem mixedData_poly : Poly (fun x : Config × ℕ × ℕ => mixedData x.1 x.2.1 x.2.2) := by
  unfold mixedData
  have p := xorNat_comp (unit_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd)))
    (unit_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd)))
  exact p.pair (p.pair (Automatic.Poly.const false))

end RSGPaper.QuarticNumericLocalRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.QuarticNumericCouplers

open RSGRecognition
open EIGNumericRuntime
open EIGNumericBits
open EIGRawCoefficients
open QuarticNumericLocalRows
open QuarticNumericModel
open QuarticNumericNative
open QuarticNumericDirections
open QuarticNumericData
open QuarticNumericLayout
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)

attribute [local irreducible] assemble lower upper firstProfile secondProfile pairing
attribute [local irreducible] QuarticNumericModel.gradient tensor coefficientAt dataPart firstMask secondMask unit

@[fun_prop] theorem dataFuel_poly : Poly dataFuel :=
  widthTokens_poly.comp (Poly.fst.pair (Poly.fst.comp Poly.snd))

@[fun_prop] theorem dataDot_poly : Poly (fun x : Config × ℕ × ℕ => dataDot x.1 x.2.1 x.2.2) :=
  QuarticNumericPalette.dot_poly.comp ((dataFuel_poly.comp Poly.fst).pair Poly.snd)

@[fun_prop] theorem swapClear_poly : Poly (fun x : Config × ℕ => swapClear x.1 x.2) :=
  assemble_poly.comp (Poly.fst.pair (upper_poly.pair (lower_poly.pair (Automatic.Poly.const false))))

@[fun_prop] theorem upperData_poly : Poly (fun x : Config × ℕ => upperData x.1 x.2) :=
  splice_comp (Poly.fst.comp Poly.fst) (by fun_prop) (Automatic.Poly.const 0) Poly.snd

@[fun_prop] theorem auxPart_poly : Poly (fun x : Config × ℕ => auxPart x.1 x.2) := by
  unfold auxPart
  have power : Poly (fun x : Config × ℕ => cap x.1.1 (4*(x.1.2.1+1))) :=
    cap_comp (Poly.fst.comp Poly.fst) (by fun_prop)
  exact Poly.nat_sub.comp (Poly.snd.pair (mod_comp Poly.snd power))

@[fun_prop] theorem tripleAt_poly : Poly (fun x : Model × ℕ × ℕ × ℕ × ℕ =>
    tripleAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold tripleAt
  let A := Model × ℕ × ℕ × ℕ × ℕ
  have support : Poly (fun x : A => [x.2.2.2.2,x.2.2.2.1,x.2.2.1,x.2.1]) := by (try dsimp [A]); fun_prop
  have t := coefficientAt_poly.comp (Poly.fst.pair support)
  exact Poly.bool_and.comp ((by (try dsimp [A]); fun_prop :
    Poly (fun x : A => !(decide (x.2.2.2.2=x.2.1) || decide (x.2.2.2.2=x.2.2.1) ||
      decide (x.2.2.2.2=x.2.2.2.1)))).pair t)

@[fun_prop] theorem tripleMask_poly : Poly (fun x : Input × ℕ × ℕ × ℕ => tripleMask x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold tripleMask
  let A := Input × ℕ × ℕ × ℕ
  have t : Poly (fun x : A × ℕ => tripleAt x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
    tripleAt_poly.comp (g := fun x : A × ℕ => (x.1.1.2,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)) (by (try dsimp [A]); fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : A) l => tripleAt x.1.2 x.2.1 x.2.2.1 x.2.2.2 l)
    t (dataIndices_poly.comp (Poly.fst.comp Poly.fst)))

attribute [local irreducible] tripleAt tripleMask

@[fun_prop] theorem triple_poly : Poly (fun x : Input × ℕ × ℕ × ℕ => triple x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold triple
  let A := Input × ℕ × ℕ × ℕ
  have c : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have i : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have j : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have k : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have e {f : A → ℕ} (h : Poly f) := unit_poly.comp (c.pair h)
  have data := xorNat_comp (xorNat_comp (e i) (e j)) (e k)
  have p := assemble_poly.comp (c.pair (data.pair (Automatic.Poly.const (0,true))))
  have rho := upperData_poly.comp (c.pair tripleMask_poly)
  have profile := firstProfile_poly.comp (c.pair p)
  have coords : Poly (fun x : A => [x.2.2.2,x.2.2.1,x.2.1]) := by (try dsimp [A]); fun_prop
  have q := coefficientAt_poly.comp ((Poly.snd.comp Poly.fst).pair coords)
  have ct := EIGLinearRuntime.xor_poly.comp (q.pair (pairing_poly.comp (c.pair (rho.pair profile))))
  exact p.pair ((xorNat_comp data (firstMask_poly.comp (c.pair rho))).pair ct)

@[fun_prop] theorem fromProfile_poly : Poly (fun x : Config × ℕ => fromProfile x.1 x.2) :=
  secondProfile_poly.comp (Poly.fst.pair lower_poly)

@[fun_prop] theorem secondSlope_poly : Poly (fun x : Config × ℕ × ℕ => secondSlope x.1 x.2.1 x.2.2) := by
  unfold secondSlope
  have a : Poly (fun x : Config × ℕ × ℕ => x.2.1) := Poly.fst.comp Poly.snd
  have b : Poly (fun x : Config × ℕ × ℕ => x.2.2) := Poly.snd.comp Poly.snd
  have applyAt {f : Config × ℕ × ℕ → ℕ} (hf : Poly f) :
      Poly (fun x : Config × ℕ × ℕ => fromProfile x.1 (f x)) :=
    fromProfile_poly.comp (Poly.fst.pair hf)
  exact xorNat_comp (xorNat_comp (applyAt (xorNat_comp a b)) (applyAt a)) (applyAt b)

attribute [local irreducible] swapClear fromProfile secondSlope

@[fun_prop] theorem secondCoefficient_poly :
    Poly (fun x : Config × ℕ × ℕ × ℕ => secondCoefficient x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold secondCoefficient
  let A := Config × ℕ × ℕ × ℕ
  have i : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have sample := swapClear_poly.comp (Poly.fst.pair (unit_poly.comp (Poly.fst.pair i)))
  have direction : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have row : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  exact pairing_poly.comp (Poly.fst.pair (row.pair (secondSlope_poly.comp (Poly.fst.pair (direction.pair sample)))))

@[fun_prop] theorem secondCoupler_poly : Poly (fun x : Config × ℕ × ℕ => secondCoupler x.1 x.2.1 x.2.2) := by
  unfold secondCoupler
  let A := Config × ℕ × ℕ
  have t : Poly (fun x : A × ℕ => secondCoefficient x.1.1 x.1.2.1 x.1.2.2 x.2) :=
    secondCoefficient_poly.comp (g := fun x : A × ℕ => (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by (try dsimp [A]); fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : A) i => secondCoefficient x.1 x.2.1 x.2.2 i)
    t (axisIndices_poly.comp Poly.fst))

attribute [local irreducible] secondCoefficient secondCoupler

@[fun_prop] theorem secondClause_poly : Poly (fun x : Config × ℕ × ℕ => secondClause x.1 x.2.1 x.2.2) := by
  unfold secondClause
  let A := Config × ℕ × ℕ
  have row : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have dir : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have m := xorNat_comp (secondMask_poly.comp (Poly.fst.pair row))
    (firstMask_poly.comp (Poly.fst.pair secondCoupler_poly))
  exact dir.pair (m.pair (Automatic.Poly.const false))

attribute [local irreducible] dataDot auxPart

@[fun_prop] theorem measured_poly : Poly (fun x : Input × ℕ × ℕ × ℕ => measured x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold measured
  let A := Input × ℕ × ℕ × ℕ
  have cfg : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have model : Poly (fun x : A => x.1.2) := Poly.snd.comp Poly.fst
  have u : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have l : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have v : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have grad {f : A → ℕ} (h : Poly f) :
      Poly (fun x : A => gradient (dataFuel x.1.1) x.1.2 (f x)) :=
    gradient_poly.comp ((dataFuel_poly.comp cfg).pair (model.pair h))
  have q := auxPart_poly.comp (cfg.pair (xorNat_comp (grad (xorNat_comp u v)) (grad v)))
  exact dataDot_poly.comp (cfg.pair (l.pair q))

@[fun_prop] theorem auxiliaryCoefficient_poly : Poly (fun x : Input × ℕ × ℕ × ℕ =>
    auxiliaryCoefficient x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold auxiliaryCoefficient
  let A := Input × ℕ × ℕ × ℕ
  have u : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have l : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have bit : Poly (fun x : A => unit x.1.1 x.2.2.2) :=
    unit_poly.comp ((Poly.fst.comp Poly.fst).pair (Poly.snd.comp (Poly.snd.comp Poly.snd)))
  have atPoint {f : A → ℕ} (h : Poly f) :
      Poly (fun x : A => measured x.1 x.2.1 x.2.2.1 (f x)) :=
    measured_poly.comp (Poly.fst.pair (u.pair (l.pair h)))
  exact EIGLinearRuntime.xor_poly.comp ((atPoint bit).pair (atPoint (Automatic.Poly.const 0)))

attribute [local irreducible] measured auxiliaryCoefficient

@[fun_prop] theorem auxiliaryMask_poly : Poly (fun x : Input × ℕ × ℕ => auxiliaryMask x.1 x.2.1 x.2.2) := by
  unfold auxiliaryMask
  let A := Input × ℕ × ℕ
  have t : Poly (fun x : A × ℕ => auxiliaryCoefficient x.1.1 x.1.2.1 x.1.2.2 x.2) :=
    auxiliaryCoefficient_poly.comp (g := fun x : A × ℕ => (x.1.1,x.1.2.1,x.1.2.2,x.2)) (by (try dsimp [A]); fun_prop)
  exact bits_value_poly.comp (Poly.list_map (f := fun (x : A) i => auxiliaryCoefficient x.1 x.2.1 x.2.2 i)
    t (dataIndices_poly.comp (Poly.fst.comp Poly.fst)))

attribute [local irreducible] auxiliaryMask upperData

@[fun_prop] theorem auxiliaryClause_poly : Poly (fun x : Input × ℕ × ℕ => auxiliaryClause x.1 x.2.1 x.2.2) := by
  unfold auxiliaryClause
  let A := Input × ℕ × ℕ
  have cfg : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have u : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have l : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have dir := direction_poly.comp (cfg.pair u)
  have first := firstMask_poly.comp (cfg.pair (upperData_poly.comp (cfg.pair auxiliaryMask_poly)))
  exact dir.pair ((xorNat_comp (auxPart_poly.comp (cfg.pair l)) first).pair (Automatic.Poly.const false))

@[fun_prop] theorem tensorTest_poly :
    Poly (fun x : Input × ℕ × ℕ × ℕ × ℕ => tensorTest x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold tensorTest
  let A := Input × ℕ × ℕ × ℕ × ℕ
  have cfg : Poly (fun x : A => x.1.1) := Poly.fst.comp Poly.fst
  have model : Poly (fun x : A => x.1.2) := Poly.snd.comp Poly.fst
  have u : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have l : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have last : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have evaluation := tensor_poly.comp ((dataFuel_poly.comp cfg).pair (model.pair (u.pair last)))
  exact Poly.bool_not.comp (dataDot_poly.comp (cfg.pair (l.pair (auxPart_poly.comp (cfg.pair evaluation)))))

attribute [local irreducible] tensorTest

@[fun_prop] theorem allowAux_poly : Poly (fun x : Input × ℕ × ℕ => allowAux x.1 x.2.1 x.2.2) := by
  unfold allowAux
  let A := Input × ℕ × ℕ
  have words : Poly (fun x : A => dataCubes x.1.1) := dataCubes_poly.comp (Poly.fst.comp Poly.fst)
  have check : Poly (fun x : (A × ℕ) × ℕ => tensorTest x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2) :=
    tensorTest_poly.comp (g := fun x : (A × ℕ) × ℕ => (x.1.1.1,x.1.1.2.1,x.1.1.2.2,x.1.2,x.2))
      (by (try dsimp [A]); fun_prop)
  have inner := list_all_poly (p := fun (x : A × ℕ) b => tensorTest x.1.1 x.1.2.1 x.1.2.2 x.2 b)
    check (words.comp Poly.fst)
  exact list_all_poly (p := fun (x : A) a => (dataCubes x.1.1).all (tensorTest x.1 x.2.1 x.2.2 a))
    inner words

end RSGPaper.QuarticNumericCouplers

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericGuards

open RSGRecognition
open QuarticNumericLocalRows
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericData
open QuarticNumericCouplers
open QuarticNumericSAT (RawGuardLiteral RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open VIGNumericVertices (productList_poly)

variable {A B : Type}

theorem filterEntries_poly [Coding A] [Coding B] [Inhabited A] [Inhabited B]
    {es : A → List B} {test : A → B → Bool} {make : A → B → Entry}
    (hE : Poly es) (hT : Poly (fun p : A × B => test p.1 p.2))
    (hM : Poly (fun p : A × B => make p.1 p.2)) :
    Poly (filterEntries es test make) := Poly.list_map hM (Poly.list_filter hT hE)

@[fun_prop] theorem firstScalars_poly : Poly firstScalars := Poly.list_map firstScalar_poly points_poly

@[fun_prop] theorem secondScalars_poly : Poly secondScalars := Poly.list_map secondScalar_poly points_poly

@[fun_prop] theorem firstUnits_poly : Poly firstUnits := by
  unfold firstUnits
  exact filterEntries_poly (productList_poly axisIndices_poly axisIndices_poly) firstUnitAllowed_poly firstUnit_poly

@[fun_prop] theorem firstPairs_poly : Poly firstPairs := by
  unfold firstPairs
  exact filterEntries_poly (productList_poly nativeIndices_poly nativeIndices_poly) (by fun_prop) firstPair_poly

@[fun_prop] theorem secondUnits_poly : Poly secondUnits := by
  unfold secondUnits
  exact filterEntries_poly (productList_poly axisIndices_poly points_poly)
    (secondAllowed_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))) secondUnit_poly

@[fun_prop] theorem outside_poly : Poly outside := by
  unfold outside
  have points := Poly.list_filter (f := fun x p => decide (dataPart x p=0))
    (Poly.nat_eq_comp dataPart_poly (Automatic.Poly.const 0)) points_poly
  have rows := Poly.list_map (f := fun (x : Config × ℕ) i => singleData x.1 x.2 i)
    (singleData_poly.comp (g := fun x : (Config × ℕ) × ℕ => (x.1.1,x.1.2,x.2)) (by fun_prop))
    (dataIndices_poly.comp Poly.fst)
  exact Poly.list_flatMap (f := fun x p => (dataIndices x).map (singleData x p)) rows points

@[fun_prop] theorem within_poly : Poly within := by
  unfold within
  have x : Poly (fun x : Config × ℕ × ℕ => x.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have l := group_poly.comp (x.pair (Poly.fst.comp Poly.snd))
  have r := group_poly.comp (x.pair (Poly.snd.comp Poly.snd))
  exact filterEntries_poly (productList_poly dataIndices_poly dataIndices_poly) (Poly.nat_eq_comp l r) withinGroup_poly

@[fun_prop] theorem mixed_poly : Poly mixed := by
  unfold mixed
  exact filterEntries_poly (productList_poly dataIndices_poly dataIndices_poly) (by fun_prop) mixedData_poly

@[fun_prop] theorem tripleAllowed_poly : Poly (fun x : ℕ × ℕ × ℕ × ℕ => tripleAllowed x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold tripleAllowed
  let A := ℕ × ℕ × ℕ × ℕ
  have s : Poly (fun x : A => x.1) := Poly.fst
  have i : Poly (fun x : A => x.2.1) := Poly.fst.comp Poly.snd
  have j : Poly (fun x : A => x.2.2.1) := Poly.fst.comp (Poly.snd.comp Poly.snd)
  have k : Poly (fun x : A => x.2.2.2) := Poly.snd.comp (Poly.snd.comp Poly.snd)
  have g {f : A → ℕ} (h : Poly f) : Poly (fun x : A => group x.1 (f x)) := group_poly.comp (s.pair h)
  have ij := Poly.nat_eq_comp (g i) (g j)
  have ik := Poly.nat_eq_comp (g i) (g k)
  have jk := Poly.nat_eq_comp (g j) (g k)
  exact Poly.bool_and.comp ((Poly.bool_not.comp (isReal_poly.comp (s.pair i))).pair
    (Poly.bool_not.comp (Poly.bool_or.comp ((Poly.bool_or.comp (ij.pair ik)).pair jk))))

@[fun_prop] theorem triples_poly : Poly triples := by
  unfold triples
  have data := dataIndices_poly.comp (Poly.fst : Poly (Prod.fst : Input → Config))
  have side : Poly (fun x : Input × ℕ × ℕ × ℕ => x.1.1.2.1) :=
    Poly.fst.comp (Poly.snd.comp (Poly.fst.comp Poly.fst))
  exact filterEntries_poly (productList_poly data (productList_poly data data))
    (tripleAllowed_poly.comp (side.pair Poly.snd)) triple_poly

@[fun_prop] theorem shared_poly : Poly shared := by unfold shared; fun_prop

@[fun_prop] theorem literalIndex_poly : Poly (fun x : ℕ × RawGuardClause => literalIndex x.1 x.2) := by
  unfold literalIndex
  exact Poly.list_findIdx (f := fun (x : ℕ × RawGuardClause) (l : RawGuardLiteral) =>
    decide (l.1=x.1)) (by fun_prop) Poly.snd

@[fun_prop] theorem channelInput_poly :
    Poly (fun x : Config × ℕ × RawGuardClause => channelInput x.1 x.2.1 x.2.2) := by
  unfold channelInput
  let A := Config × ℕ × RawGuardClause
  have cs : Poly (fun x : A => x.2.2) := Poly.snd.comp Poly.snd
  have i : Poly (fun x : A => literalIndex x.2.1 x.2.2) := literalIndex_poly.comp Poly.snd
  have raw := Poly.list_getD_comp ((0,0,false) : RawGuardLiteral) cs i
  have u := literal_poly.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair (Poly.snd.comp raw)))
  exact Poly.ite_prop (Poly.nat_lt_comp i (Poly.list_length.comp cs))
    ((Automatic.Poly.const true).pair u) (Automatic.Poly.const (false,0))

attribute [local irreducible] channelInput secondClause

@[fun_prop] theorem quadraticRows_poly :
    Poly (fun x : Config × ℕ × RawGuardClause => quadraticRows x.1 x.2.1 x.2.2) := by
  unfold quadraticRows
  let A := Config × ℕ × RawGuardClause
  have dir := direction_poly.comp (Poly.fst.pair (Poly.snd.comp channelInput_poly))
  have coefficient : Poly (fun x : A × ℕ =>
      secondClause x.1.1 (direction x.1.1 (channelInput x.1.1 x.1.2.1 x.1.2.2).2) x.2) :=
    secondClause_poly.comp ((Poly.fst.comp Poly.fst).pair ((dir.comp Poly.fst).pair Poly.snd))
  exact Poly.list_map (f := fun (x : A) m =>
    secondClause x.1 (direction x.1 (channelInput x.1 x.2.1 x.2.2).2) m)
    coefficient (points_poly.comp Poly.fst)

attribute [local irreducible] allowAux auxiliaryClause

@[fun_prop] theorem auxiliaryRows_poly :
    Poly (fun x : Input × ℕ × RawGuardClause => auxiliaryRows x.1 x.2.1 x.2.2) := by
  unfold auxiliaryRows
  let A := Input × ℕ × RawGuardClause
  have u : Poly (fun x : A => channelInput x.1.1 x.2.1 x.2.2) :=
    channelInput_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
  have reading : Poly (fun x : A × ℕ => (x.1.1,(channelInput x.1.1.1 x.1.2.1 x.1.2.2).2,x.2)) :=
    (Poly.fst.comp Poly.fst).pair ((Poly.snd.comp (u.comp Poly.fst)).pair Poly.snd)
  have allowed := Poly.list_filter (f := fun (x : A) m =>
    allowAux x.1 (channelInput x.1.1 x.2.1 x.2.2).2 m)
    (allowAux_poly.comp reading) (dataCubes_poly.comp (Poly.fst.comp Poly.fst))
  have body := Poly.list_map (f := fun (x : A) m =>
    auxiliaryClause x.1 (channelInput x.1.1 x.2.1 x.2.2).2 m) (auxiliaryClause_poly.comp reading) allowed
  exact Poly.ite (Poly.fst.comp u) body (Automatic.Poly.const [])

attribute [local irreducible] quadraticRows auxiliaryRows shared

@[fun_prop] theorem clauseRows_poly : Poly clauseRows := by
  unfold clauseRows
  have records : Poly (fun x : Request => x.2.2) := Poly.snd.comp Poly.snd
  have j : Poly (fun x : Request × RawGuardClause => x.1.2.1) := Poly.fst.comp (Poly.snd.comp Poly.fst)
  have cfg : Poly (fun x : Request × RawGuardClause => x.1.1.1) := Poly.fst.comp (Poly.fst.comp Poly.fst)
  have first := Poly.list_flatMap (f := fun (x : Request) c => quadraticRows x.1.1 x.2.1 c)
    (quadraticRows_poly.comp (cfg.pair (j.pair Poly.snd))) records
  have second := Poly.list_flatMap (f := fun (x : Request) c => auxiliaryRows x.1 x.2.1 c)
    (auxiliaryRows_poly.comp ((Poly.fst.comp Poly.fst).pair (j.pair Poly.snd))) records
  exact Poly.list_append.comp (first.pair second)

@[fun_prop] theorem allEntries_poly : Poly (fun x : Request × Bool => allEntries x.1 x.2) :=
  Poly.ite Poly.snd (shared_poly.comp (Poly.fst.comp Poly.fst))
    (Poly.list_append.comp ((shared_poly.comp (Poly.fst.comp Poly.fst)).pair (clauseRows_poly.comp Poly.fst)))

end RSGPaper.QuarticNumericGuards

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

attribute [local irreducible] posAt labAt

attribute [local irreducible] comparisonMask

attribute [local irreducible] geometry comparisonPos comparisonRows guardPosition guardRows

attribute [local irreducible] atPosition

@[fun_prop] theorem channelPlan_poly_proved : Poly (fun x : Plan × ℕ => channelPlan x.1 x.2) := by
  unfold channelPlan
  have input : Poly (fun x : Plan × ℕ => x.1.1) := Poly.fst.comp Poly.fst
  have clauses : Poly (fun x : Plan × ℕ => x.1.2) := Poly.snd.comp Poly.fst
  have req := input.pair (Poly.snd.pair clauses)
  have entries (b : Bool) := QuarticNumericGuards.allEntries_poly.comp (req.pair (Automatic.Poly.const b))
  exact (Poly.fst.comp input).pair (Poly.snd.pair ((entries false).pair (entries true)))

attribute [local irreducible] clausePart

attribute [local irreducible] channelSteps clauseStep binarySteps

end RSGPaper.QuarticNumericSteps

end

theorem solution :
OAI.MetricKMedian.Binary.Automatic.Poly fun (x : RSGPaper.QuarticNumericSteps.Plan × ℕ) =>
  RSGPaper.QuarticNumericSteps.channelPlan x.1 x.2 := by
  exact RSGPaper.QuarticNumericSteps.channelPlan_poly_proved
#print axioms solution
