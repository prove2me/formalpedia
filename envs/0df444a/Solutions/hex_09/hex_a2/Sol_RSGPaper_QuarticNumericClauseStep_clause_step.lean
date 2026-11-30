-- Prove2me | solution 1 for RSGPaper.QuarticNumericClauseStep.clause_step
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:27:29.374491+00:00
-- url     : https://prove2.me/submissions/22a2eb1b-6d85-4d48-abe5-6cccdaaab0b8

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_7e.hex_7d.Thm_RSGPaper_QuarticNumericClauseStep_direction_exact_from_clause
import Mathlib
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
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

namespace RSGPaper.QuarticEffectiveChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticFiniteIndex
open QuarticPaletteGeometry
open ColorRemovalAction

theorem flatten_add (w : ℕ) (x y : (i : Factor) → Pos (width (fun _ => w) i)) :
    flatten w (x+y) = flatten w x+flatten w y := rfl

end RSGPaper.QuarticEffectiveChart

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

theorem start_lt (w : ℕ) (i : Factor) : factorStart w (factorCode i) ≤ 14*w+2 := by
  rcases i with ⟨j,b⟩|b
  · have first : factorCode (.inl (j,b)) < 14 := by
      have h := j.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    simp only [factorStart,if_pos first]
    exact (Nat.mul_le_mul_right w first.le).trans (Nat.le_add_right _ _)
  · cases b <;> simp [factorCode,factorStart,Bool.toNat] <;> omega

theorem address_val (w : ℕ) (i : Factor) (j : Fin (width (fun _ => w) i)) :
    (addresses w ⟨i,j⟩).val = factorStart w (factorCode i)+j.val := by
  rcases i with ⟨a,b⟩|b
  · have first : factorCode (.inl (a,b)) < 14 := by
      have h := a.isLt
      cases b <;> simp [factorCode,Bool.toNat] <;> omega
    rw [factorStart,if_pos first]
    cases b
    · change j.val+w*(0+2*a.val) = (2*a.val+0)*w+j.val
      ring
    · change j.val+w*(1+2*a.val) = (2*a.val+1)*w+j.val
      ring
  · have zero : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    cases b
    · change 14*w+0 = 14*w+(14-14)+j.val
      omega
    · change 14*w+1 = 14*w+(15-14)+j.val
      omega

theorem flatten_code_add (w : ℕ) (v z : (i : Factor) → Pos (width (fun _ => w) i)) :
    vectorCode (flatten w (v+z)) = (vectorCode (flatten w v) ^^^ vectorCode (flatten w z)) := by
  rw [flatten_add,vectorCode_add]

theorem factor_insert (fuel : Word) (w : ℕ) (fits : 14*w+2 ≤ fuel.length)
    (i : Factor) (u : Pos (width (fun _ => w) i)) :
    splice fuel (factorStart w (factorCode i)) 0 (vectorCode u) =
      vectorCode (flatten w (Pi.single i u)) := by
  let s := factorStart w (factorCode i)
  let n := width (fun _ => w) i
  let single : (j : Factor) → Pos (width (fun _ => w) j) := Pi.single i u
  let v := flatten w single
  have place (j : Fin n) : (addresses w ⟨i,j⟩).val=s+j.val := address_val w i j
  apply Nat.eq_of_testBit_eq
  intro k
  rw [shiftBit fuel ((start_lt w i).trans fits)]
  change (if k < s then false else (vectorCode u).testBit (k-s)) = (vectorCode v).testBit k
  by_cases active : s ≤ k ∧ k-s < n
  · let j : Fin n := ⟨k-s,active.2⟩
    have atK : (addresses w ⟨i,j⟩).val=k := by
      rw [place]
      simp [j,Nat.add_sub_of_le active.1]
    have old := codeBit v (addresses w ⟨i,j⟩)
    rw [atK] at old
    rw [if_neg (Nat.not_lt_of_ge active.1),old,show (vectorCode u).testBit (k-s) = toBool (u j) from codeBit u j]
    have reads := congrArg (fun a => single a.1 a.2) ((addresses w).symm_apply_apply ⟨i,j⟩)
    change v (addresses w ⟨i,j⟩) = single i j at reads
    rw [reads]
    simp [single]
  · have zero : (if k < s then false else (vectorCode u).testBit (k-s)) = false := by
      by_cases h : k < s
      · exact if_pos h
      · rw [if_neg h,codeBit_out u (by omega : n ≤ k-s)]
    rw [zero]
    by_cases extent : k < 14*w+2
    · let j : Fin (14*w+2) := ⟨k,extent⟩
      let a := (addresses w).symm j
      have same : a.1 ≠ i := by
        intro eq
        have numbered : (addresses w a).val=k := congrArg Fin.val ((addresses w).apply_symm_apply j)
        obtain ⟨l,p⟩ := a
        change l=i at eq
        subst l
        rw [place] at numbered
        have pp := p.isLt
        exact active (by omega)
      rw [show (vectorCode v).testBit k = toBool (v j) from codeBit v j]
      change false = toBool (single a.1 a.2)
      unfold single
      rw [Pi.single_eq_of_ne same]
      rfl
    · rw [codeBit_out v (Nat.le_of_not_gt extent)]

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

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

namespace RSGPaper.QuarticNumericStepPositions

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericSteps
open QuarticNumericCoordinates
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticCanonicalProfiles
open QuarticChannelLayout

theorem at_factor (x : Config) (room : PositionFits x)
    (i : Factor) (a : Pos (width (fun _ => posWidth x.2.1) i)) :
    posAt x (factorCode i) (vectorCode a) =
      vectorCode (flatten (posWidth x.2.1) (Pi.single i a)) := by
  unfold posAt shiftInto
  rw [position_width]
  exact factor_insert _ _ room i a

end RSGPaper.QuarticNumericStepPositions

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericClauseStep

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericClauseInput
open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticNumericSteps
open QuarticNumericStepPositions
open QuarticNumericProfile
open QuarticNumericGlobalForms
open QuarticNumericKernelCorrect
open QuarticNumericCoordinates
open QuarticGraphSteps
open QuarticGraphColors
open QuarticCanonicalProfiles
open QuarticChannelLayout
open QuarticGuardTable

private theorem sum_positions {d : ℕ} (a : Channel → Pos d) :
    primaryGeometry 0 false (a 0)+primaryGeometry 1 false (a 1)+primaryGeometry 2 false (a 2)+
      primaryGeometry 3 false (a 3)+primaryGeometry 4 false (a 4)+primaryGeometry 5 false (a 5)+
        primaryGeometry 6 false (a 6) = clause a := by
  funext i
  rcases i with ⟨j,b⟩|b
  · cases b
    · fin_cases j <;> simp [primaryGeometry,primary,QuarticGraphSteps.clause,Pi.single_eq_of_ne]
    · simp [primaryGeometry,primary,QuarticGraphSteps.clause,Pi.single_eq_of_ne]
  · simp [primaryGeometry,primary,QuarticGraphSteps.clause,Pi.single_eq_of_ne]

variable {fuel : Word} {s : ℕ}

private theorem emitted_part (x : Config) (room : PositionFits x) (d : RawGuardClause)
    (directions : Channel → Pos (posWidth x.2.1))
    (reads : ∀ j, direction x (QuarticNumericGuards.channelInput x j.val d).2 = vectorCode (directions j))
    (j : Channel) :
    clausePart x d j.val = vectorCode (QuarticEffectiveChart.flatten (posWidth x.2.1) (primaryGeometry j false (directions j))) := by
  unfold clausePart
  rw [reads j]
  exact at_factor x room (primary j false) (directions j)

theorem clause_step_proved (fuel : Word) (s : ℕ) (field : FieldRoom fuel s)
    (room : PositionFits (config fuel s)) (positive : 0 < s) (c : RawGuardClause) (valid : ValidClause s c)
    (R : Rules (fun _ => posWidth s) (fun _ => labWidth s)) :
    StepMask (QuarticNumericGlobalForms.base (config fuel s)) R (.clause (clauseDirections (QuarticNumericSATCorrect.decode s c)))
      (clauseStep (config fuel s) c) := by
  refine ⟨?_,.nil⟩
  let x := config fuel s
  let dirs := clauseDirections (QuarticNumericSATCorrect.decode s c)
  have part (j : Channel) :=
    emitted_part x room c dirs (direction_exact_from_clause fuel s field room positive c valid) j
  change (clauseStep x c).1 = vectorCode (QuarticEffectiveChart.flatten (posWidth s) (clause dirs))
  unfold clauseStep
  simp only [Prod.fst]
  have zero := part 0
  change clausePart x c 0 = _ at zero
  have one := part 1
  change clausePart x c 1 = _ at one
  have two := part 2
  change clausePart x c 2 = _ at two
  have three := part 3
  change clausePart x c 3 = _ at three
  have four := part 4
  change clausePart x c 4 = _ at four
  have five := part 5
  change clausePart x c 5 = _ at five
  have six := part 6
  change clausePart x c 6 = _ at six
  rw [zero,one,two,three,four,five,six]
  simp only [← flatten_code_add]
  exact congrArg (fun u : Positions (fun _ => posWidth s) =>
    vectorCode (QuarticEffectiveChart.flatten (posWidth s) u)) (sum_positions dirs)

end RSGPaper.QuarticNumericClauseStep

end

theorem solution :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericStepPositions.PositionFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      0 < s →
        ∀ (c : RSGPaper.QuarticNumericSAT.RawGuardClause),
          RSGPaper.QuarticNumericClauseInput.ValidClause s c →
            ∀
              (R :
                RSGPaper.QuarticGraphColors.Rules
                  (fun (x : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.posWidth s)
                  fun (x : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.labWidth s),
              RSGPaper.QuarticNumericKernelCorrect.StepMask
                (RSGPaper.QuarticNumericGlobalForms.base (RSGPaper.QuarticNumericDirections.config fuel s)) R
                (RSGPaper.QuarticGraphColors.Step.clause
                  (RSGPaper.QuarticGuardTable.clauseDirections (RSGPaper.QuarticNumericSATCorrect.decode s c)))
                (RSGPaper.QuarticNumericSteps.clauseStep (RSGPaper.QuarticNumericDirections.config fuel s) c) := by
  exact RSGPaper.QuarticNumericClauseStep.clause_step_proved
#print axioms solution
