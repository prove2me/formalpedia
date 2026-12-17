-- Prove2me | Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
-- name    : CVQC_StatePreparation_6fca279fef
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:42:02.925868+00:00
-- url     : https://prove2.me/theorems/b5441e88-edc7-50cf-972a-dc4b959791de
-- title:
--   RSPMBQC Copy Modes
-- statement:
--   - **RSPMBQC Copy Modes.** Brickwork dimensions are public. The optional color belongs to the verifier's private setup and is absent on a real copy.
--   - **RSP Initial Key Runtime.** Original verifier key update after one retained source preparation.
--   - **RSP Initial Key Sequence.** Serialize the original computation descriptions in the order in which source banks are kept.
--   - **RSP Prepared MBQC View.** Recover the MBQC keys from the original verifier view after slicing its literal source transcript. The verifier's common input stays fixed through both stages and the private tape can include later-stage coins.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPMBQCCopyModes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCCopyModes.lean), [Lem_QSampVerif_RSPInitialKeyRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPInitialKeyRuntime.lean), [Lem_QSampVerif_RSPInitialKeySequence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPInitialKeySequence.lean), [Lem_QSampVerif_RSPPreparedMBQCView](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedMBQCView.lean), [Lem_QSampVerif_HNNativeRegularPauliTags](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeRegularPauliTags.lean), [Lem_QSampVerif_HNNativeDataTag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDataTag.lean), [Lem_QSampVerif_HNNativeTwirlChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlChart.lean), [Lem_QSampVerif_HNNativeTwirlChannels](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlChannels.lean), [Lem_QSampVerif_HNNativeLabelRotation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeLabelRotation.lean), [Lem_QSampVerif_HNNativeLabelMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeLabelMeasurement.lean), [Lem_QSampVerif_HNNativeTwirlCpa](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlCpa.lean), [Lem_QSampVerif_HNNativeDefectFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDefectFlag.lean), [Lem_QSampVerif_HNNativeTwirlProjection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlProjection.lean), [Lem_QSampVerif_HNNativeTwirlDistribution](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlDistribution.lean), [Lem_QSampVerif_HNNativeTwirlFinish](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlFinish.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCCopyModes.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_d8.hex_a0.Def_CVQC_Protocol_8de5c8fc2b
import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
import Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_89.hex_41.Def_CVQC_StatePreparation_6484c888ce
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCCopyModes


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

/-- Brickwork dimensions are public. The optional color belongs to the
verifier's private setup and is absent on a real copy. -/
structure RSPCopyShape where
  rows : ℕ
  columns : ℕ
  trapColor : Option Bool

namespace RSPCopyShape

def colorBits : Option Bool → Str
  | none => [false,false]
  | some c => [true,c]

def inputMode (color : Option Bool) (row column : ℕ) : RSPComputationMode :=
  match color with
  | none => .equatorial
  | some c => if decide ((row+column)%2 = 1) == c then .equatorial else .computational

def modes (shape : RSPCopyShape) : List RSPComputationMode :=
  (List.range shape.columns).flatMap fun column =>
    (List.range shape.rows).map fun row => inputMode shape.trapColor row column

def encode (shape : RSPCopyShape) : Str :=
  tup [tup [colorBits shape.trapColor,unary shape.rows],unary shape.columns]

theorem inputMode_trap {rows columns : ℕ} (color : Bool) (row : Fin rows) (column : Fin columns) :
    inputMode (some color) row.val column.val =
      if TrapCopy.brickColor (row,column) == color then .equatorial else .computational := rfl

@[simp] theorem modes_length (shape : RSPCopyShape) : shape.modes.length = shape.rows * shape.columns := by
  unfold modes
  suffices ∀ columns : List ℕ,
      (columns.flatMap fun column => (List.range shape.rows).map fun row =>
        inputMode shape.trapColor row column).length = shape.rows * columns.length by
    rw [this,List.length_range]
  intro columns
  induction columns with
  | nil => simp
  | cons column columns ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

private def cvqcPrivate1_parity (w : Str) : Str := [w.foldl (fun p _ => !p) false]

private theorem cvqcPrivate1_parity_spec (w : Str) : cvqcPrivate1_parity w = [decide (w.length % 2 = 1)] := by
  have h (p : Bool) : w.foldl (fun q _ => !q) p = (p ^^ decide (w.length % 2 = 1)) := by
    induction w generalizing p with
    | nil => cases p <;> rfl
    | cons _ w ih =>
      rw [List.foldl_cons,ih]
      have hOdd : decide ((w.length+1)%2 = 1) = !decide (w.length%2 = 1) := by
        by_cases hn : w.length%2 = 1
        · have hn' : ¬ (w.length+1)%2 = 1 := by omega
          simp [hn,hn']
        · have hn' : (w.length+1)%2 = 1 := by omega
          simp [hn,hn']
      rw [List.length_cons,hOdd]
      cases p <;> cases (decide (w.length % 2 = 1)) <;> rfl
  simp [cvqcPrivate1_parity,h]

private theorem cvqcPrivate1_localMode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (color : Option Bool) (p : Bool), f (colorBits color ++ [p]) =
      [match color with | none => true | some c => p == c] := by
  let mode (w : Str) := [!(w.getD 0 false) || (w.getD 1 false == w.getD 2 false)]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 mode
  refine ⟨f,hf,fun color p => ?_⟩
  cases color with
  | none => rw [h _ (by rfl)]; rfl
  | some c =>
    rw [h _ (by rfl)]
    cases c <;> cases p <;> rfl

/-- A nested pair of indexed streams generates the private source mode for
every vertex of a copy in the same column-major order used by the prover. -/
theorem modes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ shape : RSPCopyShape, f shape.encode = rspModeWord shape.modes := by
  obtain ⟨mode,hMode,hm⟩ := cvqcPrivate1_localMode_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  have hParity : PolyTimeComputable cvqcPrivate1_parity :=
    FiniteStateReadout.polytime (fun (p : Bool) _ => !p) (fun p => [p]) false
  let color := field 0 ∘ field 0
  let column := field 1 ∘ field 0
  let bit := cvqcPrivate1_parity ∘ (fun w => field 1 w ++ column w)
  have hBit : PolyTimeComputable bit := hParity.comp ((hField 1).append ((hField 1).comp (hField 0)))
  let vertex := mode ∘ (fun w => color w ++ bit w)
  obtain ⟨rows,hRows,hr⟩ := NativeTemplateStream.indexedRows_polytime
    (hMode.comp (((hField 0).comp (hField 0)).append hBit))
  let columnInput (w : Str) := tup [tup [color w,field 1 w],column w]
  have hColumn : PolyTimeComputable columnInput :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨f,hf',hStream⟩ := NativeTemplateStream.indexedRows_polytime (hRows.comp hColumn)
  refine ⟨f,hf',fun shape => ?_⟩
  unfold encode
  rw [hStream]
  have hVertex (columnNum rowNum : ℕ) :
      vertex (tup [tup [colorBits shape.trapColor,unary columnNum],unary rowNum]) =
        [(inputMode shape.trapColor rowNum columnNum).codeBit] := by
    let inner := tup [colorBits shape.trapColor,unary columnNum]
    let fields : Fin 2 → Str := ![inner,unary rowNum]
    let w := tup (List.ofFn fields)
    have h₀ : field 0 w = inner := hf 0 fields
    have h₁ : field 1 w = unary rowNum := hf 1 fields
    have hColor : color w = colorBits shape.trapColor := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hf 0 ![colorBits shape.trapColor,unary columnNum]
    have hColumnEq : column w = unary columnNum := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hf 1 ![colorBits shape.trapColor,unary columnNum]
    change mode (color w ++ cvqcPrivate1_parity (field 1 w ++ column w)) = _
    rw [hColor,h₁,hColumnEq,cvqcPrivate1_parity_spec]
    simp only [List.length_append,unary,List.length_replicate]
    rw [hm]
    cases h : shape.trapColor with
    | none => rfl
    | some c =>
      change [decide ((rowNum + columnNum) % 2 = 1) == c] = _
      simp only [inputMode]
      split <;> simp_all [RSPComputationMode.codeBit]
  have hColumnWord (j : ℕ) :
      rows (columnInput (tup [tup [colorBits shape.trapColor,unary shape.rows],unary j])) =
        (List.range shape.rows).map (fun i => (inputMode shape.trapColor i j).codeBit) := by
    let inner := tup [colorBits shape.trapColor,unary shape.rows]
    let fields : Fin 2 → Str := ![inner,unary j]
    let w := tup (List.ofFn fields)
    have h₀ : field 0 w = inner := hf 0 fields
    have h₁ : field 1 w = unary j := hf 1 fields
    have hColor : color w = colorBits shape.trapColor := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hf 0 ![colorBits shape.trapColor,unary shape.rows]
    have hColumnEq : column w = unary shape.rows := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hf 1 ![colorBits shape.trapColor,unary shape.rows]
    change rows (tup [tup [color w,field 1 w],column w]) = _
    rw [hColor,h₁,hColumnEq,hr]
    change (List.range shape.rows).flatMap (fun i =>
      vertex (tup [tup [colorBits shape.trapColor,unary j],unary i])) = _
    simp only [hVertex]
    induction List.range shape.rows with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  change ((List.range shape.columns).flatMap fun j =>
    rows (columnInput (tup [tup [colorBits shape.trapColor,unary shape.rows],unary j]))) = _
  simp only [hColumnWord,rspModeWord,modes,List.map_flatMap,List.map_map,Function.comp_def]

end RSPCopyShape

/-- Prepare vertices of all copies in their fixed order. Vertices of each
copy are consecutive, with the position fixed by its row and column. -/
def rspCopyModes (copies : List RSPCopyShape) : List RSPComputationMode := copies.flatMap RSPCopyShape.modes

theorem rspCopyModes_length (copies : List RSPCopyShape) :
    (rspCopyModes copies).length = (copies.map fun shape => shape.rows*shape.columns).sum := by
  induction copies with
  | nil => rfl
  | cons shape shapes ih => simp [rspCopyModes] at ih ⊢

theorem rspCopyModes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ copies : List RSPCopyShape, f (tup (copies.map RSPCopyShape.encode)) = rspModeWord (rspCopyModes copies) := by
  obtain ⟨mode,hMode,hm⟩ := RSPCopyShape.modes_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hMode
  refine ⟨f,hf,fun copies => ?_⟩
  rw [h,List.flatMap_map]
  simp only [rspModeWord,rspCopyModes,List.map_flatMap]
  exact List.flatMap_congr (fun shape _ => hm shape)

/-- Compile the literal Section 14 source setup from the ordered copies,
including the computational padding cells after all used MBQC vertices. -/
theorem rspSetupFromCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (copies : List RSPCopyShape) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
        tup (copies.map RSPCopyShape.encode),code]) =
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes copies) code).encode := by
  obtain ⟨mode,hMode,hm⟩ := rspCopyModes_polytime
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromModes_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let copies := mode ∘ field 6
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,copies,field 7]
  have hArgs : PolyTimeComputable (fun w => tup (args.map fun g => g w)) := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro g hg
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hMode.comp (hField 6)
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap shapes code
  let fields : Fin 8 → Str :=
    ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (shapes.map RSPCopyShape.encode),code]
  let w := tup (List.ofFn fields)
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,copies,List.map_cons,List.map_nil,Function.comp_apply,show ∀ j, field j w = fields j from
    fun j => hF j fields]
  change setup (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
    mode (tup (shapes.map RSPCopyShape.encode)),code]) = _
  rw [hm,hs]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPInitialKeyRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval
open scoped Matrix

/-- Original verifier key update after one retained source preparation. -/
def rspInitialPadKey (label : RSPComputationLabel) (x : Bool) (t : ZMod 8) : ZMod 2 × ZMod 8 :=
  match label with
  | .computational b => ((b.toNat : ZMod 2),t)
  | .equatorial u => ((x.toNat : ZMod 2),equatorPadExponent (x.toNat : ZMod 2) u)

noncomputable def RSPComputationLabel.state : RSPComputationLabel → Bool → ℂ
  | .computational b => Pi.single b 1
  | .equatorial u => equatorialState u

noncomputable def RSPComputationLabel.unpadded : RSPComputationLabel → Bool → ℂ
  | .computational _ => Pi.single false 1
  | .equatorial _ => equatorialState 0

/-- The literal X/T keys represent the same prepared computation qubit. -/
theorem rspInitialPadKey_state (label : RSPComputationLabel) (x : Bool) (t : ZMod 8) :
    let key := rspInitialPadKey label x t
    ∃ z : ℂ, ‖z‖ = 1 ∧ padXT key.1 key.2 *ᵥ label.unpadded = z • label.state := by
  cases label with
  | computational b =>
    refine ⟨1,norm_one,?_⟩
    simpa only [rspInitialPadKey, RSPComputationLabel.unpadded,RSPComputationLabel.state,one_smul] using
      rspComputationalPad_state b t
  | equatorial u => exact padXT_apply_equator (x.toNat : ZMod 2) u

/-- A four-bit fixed seed supplies an independent bit and a uniform phase
word. One field is used for each of the two source preparation modes. -/
def rspInitialPadKeyOfCoins (label : RSPComputationLabel) (seed : Qubits 4) : ZMod 2 × ZMod 8 :=
  rspInitialPadKey label (seed 0) (ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail seed)))

private def cvqcPrivate2_decodeLabel (raw : Str) : RSPComputationLabel :=
  if raw.getD 0 false then .equatorial (raw.tail.length : ZMod 8) else .computational (raw.getD 1 false)

private theorem cvqcPrivate2_decodeLabel_encode (label : RSPComputationLabel) : cvqcPrivate2_decodeLabel label.encode = label := by
  cases label with
  | computational b => rfl
  | equatorial u =>
    change RSPComputationLabel.equatorial (((unary u.val).length : ℕ) : ZMod 8) = _
    simp only [unary,List.length_replicate,ZMod.natCast_zmod_val]

private def cvqcPrivate2_evaluateKey (w : Str) : Str :=
  let label := cvqcPrivate2_decodeLabel (packetEvaluationKey w)
  let seed : Qubits 4 := fun j => (packetCiphertext w).getD j.val false
  MBQCPadWord.word (rspInitialPadKeyOfCoins label seed)

/-- Compute the original X/T key code from the retained source label and
four fresh private coins. The code applies to either preparation mode. -/
theorem rspInitialPadKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (label : RSPComputationLabel) (seed : Qubits 4),
      f (tup [label.encode,List.ofFn seed]) = MBQCPadWord.word (rspInitialPadKeyOfCoins label seed) := by
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 26 cvqcPrivate2_evaluateKey
  refine ⟨f,hf,?_⟩
  intro label seed
  have hLen : label.encode.length ≤ 8 := by
    cases label with
    | computational _ =>
      change 2 ≤ 8
      decide
    | equatorial u =>
      have hu : u.val < 8 := ZMod.val_lt u
      simp only [RSPComputationLabel.encode,List.length_cons,unary,List.length_replicate]
      omega
  have hPacked : (tup [label.encode,List.ofFn seed]).length ≤ 26 := by
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.length_append,selfDelim_length,
      List.length_ofFn,List.length_nil]
    omega
  rw [hs _ hPacked]
  simp only [cvqcPrivate2_evaluateKey,packetEvaluationKey_tup,packetCiphertext_tup,cvqcPrivate2_decodeLabel_encode]
  have hRead : (fun i : Fin 4 => (List.ofFn seed).getD i.val false) = seed := by
    funext i
    have hi : i.val < (List.ofFn seed).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
  rw [hRead]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPInitialKeySequence


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- Serialize the original computation descriptions in the order in which
source banks are kept. -/
theorem rspVerifierComputationDescriptions_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        modes.length ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          tup (log.retained.reverse.map fun record => (rspComputationLabel record).encode) :=
  rspVerifierRetainedRows_polytime hS _ (rspIndexedComputationLabel_polytime hS)

/-- Consecutive four-bit fair-coin fields supply the private X/T keys. -/
def rspInitialPadSeedAt (raw : Str) (i : ℕ) : Qubits 4 :=
  fun j => raw.getD (4*i+j.val) false

def rspInitialPadKeysWord (labels : List RSPComputationLabel) (n : ℕ) (tape : Str) : Str :=
  tup ((List.range n).map fun i =>
    MBQCPadWord.word (rspInitialPadKeyOfCoins (labels.getD i (.computational false)) (rspInitialPadSeedAt tape i)))

/-- Generate the literal initial keys for all used MBQC inputs from the
first requested labels and the fresh private tape. -/
theorem rspInitialPadKeysWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (labels : List RSPComputationLabel) (n : ℕ) (tape : Str), n ≤ labels.length →
      f (tup [tup [tup (labels.map RSPComputationLabel.encode),tape],unary n]) =
        rspInitialPadKeysWord labels n tape := by
  obtain ⟨key,hKey,hk⟩ := rspInitialPadKey_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let header := field 0
  let index := field 1
  let word := field 0 ∘ header
  let seed := field 1 ∘ header
  let label (w : Str) := lookup (tup [index w,word w])
  have hLabel : PolyTimeComputable label := hLookup.comp ((hField 1).tup2 ((hField 0).comp (hField 0)))
  let offset := TicketWordAssembly.affineField 4 0
  let wrap := StringTransducers.rewriteBits (encNat 4) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let bits (w : Str) := read (offset (index w) ++ wrap (seed w))
  have hBits : PolyTimeComputable bits := hRead.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hField 1)).append (hWrap.comp ((hField 1).comp (hField 0))))
  let one (w : Str) := selfDelim (key (tup [label w,bits w]))
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp (hKey.comp (hLabel.tup2 hBits))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro labels n tape hN
  let encoded := labels.map RSPComputationLabel.encode
  let headerWord := tup [tup encoded,tape]
  let record (i : ℕ) := tup [headerWord,unary i]
  have hOneSpec (i : ℕ) (hi : i < n) : one (record i) = selfDelim
      (MBQCPadWord.word (rspInitialPadKeyOfCoins (labels.getD i (.computational false)) (rspInitialPadSeedAt tape i))) := by
    let w := record i
    have hHeader : header w = headerWord := hF 0 ![headerWord,unary i]
    have hIdx : index w = unary i := hF 1 ![headerWord,unary i]
    have hWord : word w = tup encoded := by
      change field 0 (header w) = _
      rw [hHeader]
      exact hF 0 ![tup encoded,tape]
    have hSeed : seed w = tape := by
      change field 1 (header w) = _
      rw [hHeader]
      exact hF 1 ![tup encoded,tape]
    have hLabelEq : label w = (labels.getD i (.computational false)).encode := by
      have hValid := hi.trans_le hN
      have hi' : i < encoded.length := by simpa [encoded] using hValid
      dsimp only [label]
      rw [hIdx,hWord,hl encoded i hi',List.getD_eq_getElem _ _ hValid]
      change (labels.map RSPComputationLabel.encode)[i] = (labels[i]).encode
      rw [List.getElem_map]
    have hBitsEq : bits w = List.ofFn (rspInitialPadSeedAt tape i) := by
      dsimp only [bits,offset]
      rw [hIdx,hSeed,TicketWordAssembly.affineField_spec,Nat.add_zero]
      have ht : wrap tape = encNat 4 ++ tape := by simp [wrap,StringTransducers.rewriteBits]
      rw [ht]
      exact hr _ _ _
    change selfDelim (key (tup [label w,bits w])) = _
    rw [hLabelEq,hBitsEq,hk]
  rw [hs]
  change (List.range n).flatMap (fun i => one (record i)) = _
  rw [List.flatMap_congr (fun i hi => hOneSpec i (List.mem_range.mp hi))]
  simp only [rspInitialPadKeysWord,tup,List.flatMap_map]

/-- The original clipped reports determine the MBQC key table. The fresh
private key tape is supplied separately from the per-attempt source tape. -/
theorem rspVerifierInitialPads_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (sourceTape code : Str)
        (m : ℕ) (keyTape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → m ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) sourceTape raw
        modes.length ≤ log.retained.length →
        f (tup [rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes sourceTape code
          (V.view input sourceTape tr),keyTape,unary m]) =
          rspInitialPadKeysWord (log.retained.reverse.map rspComputationLabel) m keyTape := by
  obtain ⟨labels,hLabels,hl⟩ := rspVerifierComputationDescriptions_polytime hS
  obtain ⟨keys,hKeys,hk⟩ := rspInitialPadKeysWord_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let header (w : Str) := tup [labels (field 0 w),field 1 w]
  have hHeader : PolyTimeComputable header := (hLabels.comp (hField 0)).tup2 (hField 1)
  refine ⟨fun w => keys (tup [header w,field 2 w]),hKeys.comp (hHeader.tup2 (hField 2)),?_⟩
  intro V input tr C₀ d κ L bits modes tape code m keyTape hC hd hdK hm
  dsimp only
  intro hKept
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let ctx := rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)
  let fields : Fin 3 → Str := ![ctx,keyTape,unary m]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = ctx := hF 0 fields
  have h₁ : field 1 w = keyTape := hF 1 fields
  have h₂ : field 2 w = unary m := hF 2 fields
  change keys (tup [header w,field 2 w]) = _
  dsimp only [header]
  rw [h₀,h₁,h₂,hl V input tr C₀ d κ L bits modes tape code hC hd hdK hKept]
  simpa only [List.map_map,Function.comp_def] using
    hk (log.retained.reverse.map rspComputationLabel) m keyTape
      (by simpa only [List.length_map,List.length_reverse] using hm.trans hKept)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedMBQCView


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate4_runtimeCounterInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup),
      f (rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        (V.view x tape tr)) =
      rspVerifierCounterInput p.calibration p.defect p.security p.depth p.bits (tr.length/2) p.modes tape p.evalCode
        (V.view x tape tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨half,hHalf,hH⟩ := UnaryVariableDivision.div (argument (0 : Fin 1)) (constant 2)
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let counts := count ∘ field 4
  let attempt (w : Str) := half (selfDelim (counts w))
  have hAttempt : PolyTimeComputable attempt := hHalf.comp
    (StringTransducers.selfDelim_polytime.comp (hCount.comp (hField 4)))
  let header (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 4 w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [field 0,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> apply hField
  refine ⟨fun w => tup [header w,attempt w],hHeader.tup2 hAttempt,?_⟩
  intro V x tape tr p
  let H := rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape
  let view := V.view x tape tr
  let a : Fin 5 → Str := ![H,unary p.side,rspModeWord p.modes,p.evalCode,view]
  let w := tup (List.ofFn a)
  have hF' (i : Fin 5) : field i w = a i := hF i a
  have hHeaderEq : header w = tup [H,rspModeWord p.modes,p.evalCode,view] := by
    change tup [field 0 w,field 2 w,field 3 w,field 4 w] = _
    rw [hF' 0,hF' 2,hF' 3,hF' 4]
    rfl
  have hAttemptEq : attempt w = unary (tr.length/2) := by
    change half (selfDelim (count (field 4 w))) = _
    rw [show field 4 w = view from hF' 4,hc V x tape tr]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hH (fun _ : Fin 1 => tr.length)
  change tup [header w,attempt w] = _
  rw [hHeaderEq,hAttemptEq]
  rfl

/-- Recover the MBQC keys from the original verifier view after slicing
its literal source transcript. The verifier's common input stays fixed
through both stages and the private tape can include later-stage coins. -/
theorem rspMBQCKeysFromView_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape : Str) (tr : List (Str × Str)) (sourceRounds m : ℕ)
        (p : RSPPublicSetup),
        let past := tr.take sourceRounds
        let sourceView := V.view x tape past
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        setup sourceView = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        f (tup [unary sourceRounds,unary m,keyTape,V.view x tape tr]) =
          rspInitialPadKeysWord (log.retained.reverse.map rspComputationLabel) m keyTape := by
  obtain ⟨cut,hCut,hc⟩ := verifierPrefixView_polytime
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨counter,hCounter,ht⟩ := cvqcPrivate4_runtimeCounterInput_polytime
  obtain ⟨keys,hKeys,hk⟩ := rspVerifierInitialPads_polytime hS
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let original (w : Str) := cut (tup [field 0 w,field 3 w])
  have hOriginal : PolyTimeComputable original := hCut.comp ((hField 0).tup2 (hField 3))
  let context := counter ∘ attach ∘ original
  have hContext : PolyTimeComputable context := hCounter.comp (hAttach.comp hOriginal)
  let pack (w : Str) := tup [context w,field 2 w,field 1 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [context,field 2,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hContext
    · exact hField 2
    · exact hField 1
  refine ⟨keys ∘ pack,hKeys.comp hPack,?_⟩
  intro V x tape keyTape tr sourceRounds m p past sourceView log hp hValid hm hKept
  let a : Fin 4 → Str := ![unary sourceRounds,unary m,keyTape,V.view x tape tr]
  let w := tup (List.ofFn a)
  have hF' (i : Fin 4) : field i w = a i := hF i a
  have hOriginalEq : original w = sourceView := by
    change cut (tup [field 0 w,field 3 w]) = _
    rw [hF' 0,hF' 3]
    exact hc V x tape tr sourceRounds
  have hCtx : context w = rspVerifierCounterInput p.calibration p.defect p.security p.depth p.bits (past.length/2)
      p.modes tape p.evalCode sourceView := by
    change counter (attach (original w)) = _
    rw [hOriginalEq,ha V p x tape past hp,ht V x tape past p]
  change keys (tup [context w,field 2 w,field 1 w]) = _
  rw [hCtx,hF' 2,hF' 1]
  exact hk V x past p.calibration p.defect p.security p.depth p.bits p.modes tape p.evalCode m keyTape
    hValid.1 hValid.2.1 hValid.2.2.1 hm hKept

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeRegularPauliTags


set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag ExtendedPauli
open scoped Matrix

abbrev regularTagCount := headTagTail 9 + 2

/-- X, G and Z tracks of each source coordinate in the first of the two
native normal-form tags. -/
def regularTagCoordinate (j : Fin 9) : TagCoordinate regularTagCount where
  x := ⟨j.val + 1 + 1, by change _ < 58; omega⟩
  g := ⟨9 + j.val + 1 + 1, by change _ < 58; omega⟩
  z := ⟨9 + (9 + j.val) + 1 + 1, by change _ < 58; omega⟩
  xg h := by
    have h' := congrArg Fin.val h
    change j.val + 1 + 1 = 9 + j.val + 1 + 1 at h'
    omega
  xz h := by
    have h' := congrArg Fin.val h
    change j.val + 1 + 1 = 9 + (9 + j.val) + 1 + 1 at h'
    omega
  gz h := by
    have h' := congrArg Fin.val h
    change 9 + j.val + 1 + 1 = 9 + (9 + j.val) + 1 + 1 at h'
    omega

private def cvqcPrivate5_secondTagWire (j : Fin 29) : Fin regularTagCount :=
  ⟨27 + j.val + 1 + 1, by change _ < 58; omega⟩

theorem headedPauliLabels_phase (b : Qubits regularTagCount) :
    (headedPauliLabels 9 b).1.phase = phaseTag ![b 0, b 1] := rfl

theorem headedPauliLabels_letter (b : Qubits regularTagCount) (j : Fin 9) :
    (headedPauliLabels 9 b).1.word j =
      ⟨b (regularTagCoordinate j).x, b (regularTagCoordinate j).g, b (regularTagCoordinate j).z⟩ := rfl

theorem headedPauliLabels_second (b : Qubits regularTagCount) :
    (headedPauliLabels 9 b).2 = normalTag 9 (fun j => b (cvqcPrivate5_secondTagWire j)) := rfl

@[simp] theorem flipAt_apply_eq {n : ℕ} (i : Fin n) (b : Qubits n) :
    flipAt i b i = !(b i) := Function.update_self _ _ _

theorem flipAt_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (b : Qubits n) :
    flipAt i b j = b j := Function.update_of_ne h _ _

/-- All three coordinates are separated across sites and away from the phase
bits and the second tag. -/
private theorem cvqcPrivate5_firstTag_disjoint (j k : Fin 9) (hjk : j ≠ k) :
    (regularTagCoordinate j).x ≠ (regularTagCoordinate k).x ∧
    (regularTagCoordinate j).g ≠ (regularTagCoordinate k).g ∧
    (regularTagCoordinate j).z ≠ (regularTagCoordinate k).z := by
  have hv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply hv
  all_goals
    have he := congrArg Fin.val h
    simp only [regularTagCoordinate] at he
    omega

theorem regularTag_cross_XG (j k : Fin 9) : (regularTagCoordinate j).x ≠ (regularTagCoordinate k).g := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_cross_XZ (j k : Fin 9) : (regularTagCoordinate j).x ≠ (regularTagCoordinate k).z := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_cross_GZ (j k : Fin 9) : (regularTagCoordinate j).g ≠ (regularTagCoordinate k).z := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_X_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).x ≠ (regularTagCoordinate k).x := (cvqcPrivate5_firstTag_disjoint j k h).1

theorem regularTag_G_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).g ≠ (regularTagCoordinate k).g := (cvqcPrivate5_firstTag_disjoint j k h).2.1

theorem regularTag_Z_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).z ≠ (regularTagCoordinate k).z := (cvqcPrivate5_firstTag_disjoint j k h).2.2

private theorem cvqcPrivate5_phase_before_XZ (j : Fin 9) (p : Fin 2) :
    p.castLE (by decide : 2 ≤ regularTagCount) ≠ (regularTagCoordinate j).x ∧
      p.castLE (by decide : 2 ≤ regularTagCount) ≠ (regularTagCoordinate j).z := by
  constructor <;> intro h
  all_goals
    have he := congrArg Fin.val h
    simp only [regularTagCoordinate, Fin.val_castLE] at he
    omega

private theorem cvqcPrivate5_second_after_XZ (j : Fin 9) (p : Fin 29) :
    cvqcPrivate5_secondTagWire p ≠ (regularTagCoordinate j).x ∧ cvqcPrivate5_secondTagWire p ≠ (regularTagCoordinate j).z := by
  constructor <;> intro h
  all_goals
    have he := congrArg Fin.val h
    simp only [cvqcPrivate5_secondTagWire, regularTagCoordinate] at he
    omega

private theorem cvqcPrivate5_left_xTag (j : Fin 9) (b : Qubits regularTagCount) :
    headedPauliLabels 9 (flipAt (regularTagCoordinate j).x b) =
      (xWord (coordinateMask j) * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  apply Prod.ext
  · apply ExtendedPauli.ext
    · simp only [mul_phase, xWord, ExtendedPauliLetter.phaseTwist, Bool.false_and, Bool.toNat_false,
        mul_zero, add_zero, Nat.cast_zero, zero_add, Finset.sum_const_zero, headedPauliLabels_phase]
      have h₀ : (0 : Fin regularTagCount) ≠ (regularTagCoordinate j).x := (cvqcPrivate5_phase_before_XZ j 0).1
      have h₁ : (1 : Fin regularTagCount) ≠ (regularTagCoordinate j).x := (cvqcPrivate5_phase_before_XZ j 1).1
      rw [flipAt_apply_ne h₀, flipAt_apply_ne h₁]
    · funext i
      simp only [mul_word, headedPauliLabels_letter, xWord, ExtendedPauliLetter.product, Bool.false_xor,
        Bool.false_and, Bool.xor_false]
      rw [flipAt_apply_ne (regularTag_cross_XG j i).symm, flipAt_apply_ne (regularTag_cross_XZ j i).symm]
      by_cases h : i = j
      · subst i
        simp [coordinateMask]
      · simp [coordinateMask, h, flipAt_apply_ne (regularTag_X_ne i j h)]
  · rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    exact flipAt_apply_ne (cvqcPrivate5_second_after_XZ j p).1 b

private theorem cvqcPrivate5_zWord_left_phase (j : Fin 9) (g : ExtendedPauli 9) :
    (zWord (coordinateMask j) * g).phase =
      (if xor ((g.word j).x) ((g.word j).g) then 2 else 0) + g.phase := by
  simp only [mul_phase, zWord, zero_add]
  rw [Finset.sum_eq_single j]
  · simp only [coordinateMask, decide_true, ExtendedPauliLetter.phaseTwist, Bool.true_and,
      Bool.false_and, Bool.toNat_false, mul_zero, add_zero]
    cases (g.word j).x <;> cases (g.word j).g <;> norm_num [add_comm]
    exact (show (4 : ZMod 4) = 0 by decide)
  · intro i _ hi
    simp [coordinateMask, hi, ExtendedPauliLetter.phaseTwist]
  · simp

private def cvqcPrivate5_zTagCarry (j : Fin 9) (b : Qubits regularTagCount) : Qubits regularTagCount :=
  if xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g) then flipAt 1 b else b

private theorem cvqcPrivate5_tags_flip_central (b : Qubits regularTagCount) :
    headedPauliLabels 9 (flipAt 1 b) =
      (central 9 2 * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  apply Prod.ext
  · rw [central_left_coords]
    apply ExtendedPauli.ext
    · rw [headedPauliLabels_phase]
      change phaseTag ![flipAt 1 b 0, flipAt 1 b 1] = 2 + (headedPauliLabels 9 b).1.phase
      rw [flipAt_apply_ne (show (0 : Fin regularTagCount) ≠ 1 by decide),
        flipAt_apply_eq, headedPauliLabels_phase, add_comm]
      exact phaseTag_flip_high ![b 0, b 1]
    · funext i
      change (headedPauliLabels 9 (flipAt 1 b)).1.word i = (headedPauliLabels 9 b).1.word i
      simp only [headedPauliLabels_letter]
      have hx : (regularTagCoordinate i).x ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      have hg : (regularTagCoordinate i).g ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      have hz : (regularTagCoordinate i).z ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      simp only [flipAt_apply_ne hx, flipAt_apply_ne hg, flipAt_apply_ne hz]
  · rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    apply flipAt_apply_ne
    intro h
    have he := congrArg Fin.val h
    simp only [cvqcPrivate5_secondTagWire] at he
    change _ = 1 at he
    omega

private theorem cvqcPrivate5_left_zTag (j : Fin 9) (b : Qubits regularTagCount) :
    headedPauliLabels 9 (cvqcPrivate5_zTagCarry j (flipAt (regularTagCoordinate j).z b)) =
      (zWord (coordinateMask j) * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  have hPhase : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).1.phase =
      (headedPauliLabels 9 b).1.phase := by
    have h₀ : (0 : Fin regularTagCount) ≠ (regularTagCoordinate j).z := (cvqcPrivate5_phase_before_XZ j 0).2
    have h₁ : (1 : Fin regularTagCount) ≠ (regularTagCoordinate j).z := (cvqcPrivate5_phase_before_XZ j 1).2
    simp only [headedPauliLabels_phase, flipAt_apply_ne h₀, flipAt_apply_ne h₁]
  have hWord : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).1.word =
      (zWord (coordinateMask j) * (headedPauliLabels 9 b).1).word := by
    funext i
    simp only [mul_word, headedPauliLabels_letter, zWord, ExtendedPauliLetter.product,
      Bool.false_xor, Bool.false_and, Bool.xor_false]
    rw [flipAt_apply_ne (regularTag_cross_XZ i j), flipAt_apply_ne (regularTag_cross_GZ i j)]
    by_cases h : i = j
    · subst i
      simp [coordinateMask]
    · simp [coordinateMask, h, flipAt_apply_ne (regularTag_Z_ne i j h)]
  have hSecond : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).2 = (headedPauliLabels 9 b).2 := by
    rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    exact flipAt_apply_ne (cvqcPrivate5_second_after_XZ j p).2 b
  unfold cvqcPrivate5_zTagCarry
  rw [flipAt_apply_ne (regularTag_cross_XZ j j), flipAt_apply_ne (regularTag_cross_GZ j j)]
  have hp := cvqcPrivate5_zWord_left_phase j (headedPauliLabels 9 b).1
  simp only [headedPauliLabels_letter] at hp
  cases h : xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g)
  · simp only [h, Bool.false_eq_true, if_false, zero_add] at hp ⊢
    exact Prod.ext (ExtendedPauli.ext (hPhase.trans hp.symm) hWord) hSecond
  · simp only [h, if_true] at hp ⊢
    rw [cvqcPrivate5_tags_flip_central]
    exact Prod.ext ((central_left_coords _ _).trans
      (ExtendedPauli.ext (by rw [hPhase, hp]) hWord)) hSecond

private theorem cvqcPrivate5_coordinate_x_inv (j : Fin 9) : (xWord (coordinateMask j))⁻¹ = xWord (coordinateMask j) := by
  apply inv_eq_of_mul_eq_one_left
  rw [xWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨xor (coordinateMask j i) (coordinateMask j i), false, false⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem cvqcPrivate5_coordinate_z_inv (j : Fin 9) : (zWord (coordinateMask j))⁻¹ = zWord (coordinateMask j) := by
  apply inv_eq_of_mul_eq_one_left
  rw [zWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨false, false, xor (coordinateMask j i) (coordinateMask j i)⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem cvqcPrivate5_centralTwo_inv : (central 9 2)⁻¹ = central 9 2 :=
  inv_eq_of_mul_eq_one_left (central_two_squared 9)

abbrev RegularPauliBasis (n : ℕ) := (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n

private theorem cvqcPrivate5_regularTagTranslate {n : ℕ} (g : ExtendedPauli 9) (v : RegularPauliBasis n → ℂ)
    (r : ExtendedPauli 9 × ExtendedPauli 9) (a : Qubits n) :
    (groupDilationAction g *ᵥ v) (r, a) = v ((g⁻¹ * r.1, r.2), a) := by
  classical
  simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]

/-- The coherent tag slices with the original phase and body wires retained. -/
noncomputable def regularTagAmplitudes {n : ℕ} (v : RegularPauliBasis n → ℂ) (b : Qubits regularTagCount) :
    QState (n + 1) :=
  phaseAnchorInput (fun a => v (headedPauliLabels 9 b, a))

theorem headedRegularState_eq_regularTagAmplitudes {n : ℕ} (v : RegularPauliBasis n → ℂ) :
    headedRegularState v = NativeFiniteChoice.state regularTagCount (regularTagAmplitudes v) := rfl

theorem regularTagAmplitudes_X {n : ℕ} (v : RegularPauliBasis n → ℂ) (j : Fin 9) (b : Qubits regularTagCount) :
    regularTagAmplitudes (groupDilationAction (xWord (coordinateMask j)) *ᵥ v) b =
      regularTagAmplitudes v (flipAt (regularTagCoordinate j).x b) := by
  unfold regularTagAmplitudes
  apply congrArg phaseAnchorInput
  funext a
  rw [cvqcPrivate5_regularTagTranslate, cvqcPrivate5_coordinate_x_inv, cvqcPrivate5_left_xTag]

private theorem cvqcPrivate5_regularTagAmplitudes_minus {n : ℕ} (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v) (b : Qubits regularTagCount) (y : Qubits (n + 1)) :
    regularTagAmplitudes v (flipAt 1 b) y = -regularTagAmplitudes v b y := by
  have ha (a : Qubits n) : v (headedPauliLabels 9 (flipAt 1 b), a) = -v (headedPauliLabels 9 b, a) := by
    have h := congrFun hV (headedPauliLabels 9 b, a)
    rw [cvqcPrivate5_regularTagTranslate, cvqcPrivate5_centralTwo_inv] at h
    rw [cvqcPrivate5_tags_flip_central]
    exact h
  simp only [regularTagAmplitudes, phaseAnchorInput, NativePacket.withPacket, ha]
  split <;> simp

theorem regularTagAmplitudes_Z {n : ℕ} (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v)
    (j : Fin 9) (b : Qubits regularTagCount) (y : Qubits (n + 1)) :
    regularTagAmplitudes (groupDilationAction (zWord (coordinateMask j)) *ᵥ v) b y =
      (regularTagCoordinate j).signedZ (fun u => regularTagAmplitudes v u y) b := by
  have hLift : regularTagAmplitudes (groupDilationAction (zWord (coordinateMask j)) *ᵥ v) b =
      regularTagAmplitudes v (cvqcPrivate5_zTagCarry j (flipAt (regularTagCoordinate j).z b)) := by
    unfold regularTagAmplitudes
    apply congrArg phaseAnchorInput
    funext a
    rw [cvqcPrivate5_regularTagTranslate, cvqcPrivate5_coordinate_z_inv, cvqcPrivate5_left_zTag]
  rw [hLift]
  simp only [cvqcPrivate5_zTagCarry, TagCoordinate.signedZ,
    flipAt_apply_ne (regularTag_cross_XZ j j), flipAt_apply_ne (regularTag_cross_GZ j j)]
  cases h : xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g)
  · simp [answerSign]
  · simp [answerSign, cvqcPrivate5_regularTagAmplitudes_minus v hV]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDataTag


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag ExtendedPauli
open scoped Matrix

private def cvqcPrivate6_chartTags (coords : List (Fin 9)) : Layered regularTagCount :=
  (coords.map fun j => (regularTagCoordinate j).dataChart).flatten

/-- The nine retained data bits, with each tag site transformed independently. -/
def retainedDataTagCircuit : Layered regularTagCount := cvqcPrivate6_chartTags (List.finRange 9)

private theorem cvqcPrivate6_chartTags_X (l : List (Fin 9)) (j : Fin 9) (v : QState regularTagCount) :
    runLayered (cvqcPrivate6_chartTags l) (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered (cvqcPrivate6_chartTags l) v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  by_cases h : j = k
  · subst k
    exact TagCoordinate.dataChart_X _ _
  · exact TagCoordinate.dataChart_X_offCoordinate _ _ (regularTag_X_ne j k h)
      (regularTag_cross_XG j k) (regularTag_cross_XZ j k) _

private theorem cvqcPrivate6_chartTags_phase_X_off (l : List (Fin 9)) (j : Fin 9) (hj : j ∉ l) (v : QState regularTagCount) :
    runLayered (cvqcPrivate6_chartTags l) (bitPhase (regularTagCoordinate j).x v) =
      bitPhase (regularTagCoordinate j).x (runLayered (cvqcPrivate6_chartTags l) v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have he : j ≠ k := fun he => hj (he.symm ▸ hk)
  exact TagCoordinate.dataChart_phase_offCoordinate _ _
    (regularTag_X_ne j k he) (regularTag_cross_XZ j k) _

private theorem cvqcPrivate6_chartTags_Z (l : List (Fin 9)) (hL : l.Nodup) (j : Fin 9) (v : QState regularTagCount) :
    runLayered (cvqcPrivate6_chartTags l) ((regularTagCoordinate j).signedZ v) =
      if j ∈ l then bitPhase (regularTagCoordinate j).x (runLayered (cvqcPrivate6_chartTags l) v)
      else (regularTagCoordinate j).signedZ (runLayered (cvqcPrivate6_chartTags l) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons k l ih =>
    have hRun (a b : Layered regularTagCount) (u : QState regularTagCount) :
        runLayered (a ++ b) u = runLayered b (runLayered a u) := List.foldl_append
    have hL' := List.nodup_cons.mp hL
    change runLayered ((regularTagCoordinate k).dataChart ++ cvqcPrivate6_chartTags l) _ =
      if j ∈ k::l then bitPhase _ (runLayered ((regularTagCoordinate k).dataChart ++ cvqcPrivate6_chartTags l) v)
      else (regularTagCoordinate j).signedZ (runLayered ((regularTagCoordinate k).dataChart ++ cvqcPrivate6_chartTags l) v)
    simp only [hRun]
    by_cases h : j = k
    · subst k
      simp only [List.mem_cons_self, if_true, TagCoordinate.dataChart_Z]
      exact cvqcPrivate6_chartTags_phase_X_off l j hL'.1 _
    · rw [TagCoordinate.dataChart_Z_offCoordinate _ _ _ (regularTag_X_ne j k h) (regularTag_cross_XZ j k)
        (regularTag_cross_XG k j).symm (regularTag_cross_GZ j k) (regularTag_cross_XZ k j).symm
        (regularTag_cross_GZ k j).symm (regularTag_Z_ne j k h), ih hL'.2]
      simp only [List.mem_cons, h, false_or]

theorem retainedDataTagCircuit_X (j : Fin 9) (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered retainedDataTagCircuit v) :=
  cvqcPrivate6_chartTags_X _ _ _

theorem retainedDataTagCircuit_Z (j : Fin 9) (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit ((regularTagCoordinate j).signedZ v) =
      bitPhase (regularTagCoordinate j).x (runLayered retainedDataTagCircuit v) := by
  exact (cvqcPrivate6_chartTags_Z (List.finRange 9) (List.nodup_finRange 9) j v).trans (if_pos (List.mem_finRange j))

/-- The retained data occupies the first normal tag's X track after the chart. -/
def retainedDataWire (n : ℕ) (j : Fin 9) : Fin (regularTagWidth n) :=
  selectorWire (n + 1) regularTagCount (regularTagCoordinate j).x

private def cvqcPrivate6_runPhaseOnTags : Layered regularTagCount := [[.h 1], [.s 0], [.h 0]]

private theorem cvqcPrivate6_centralFlagBasis_as_selector (n : ℕ) :
    centralFlagBasis n 9 = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) cvqcPrivate6_runPhaseOnTags := rfl

private theorem cvqcPrivate6_low_high_offData (j : Fin 9) (i : Fin regularTagCount) (h : i.val < 2) :
    (regularTagCoordinate j).x ≠ i ∧ (regularTagCoordinate j).g ≠ i ∧ (regularTagCoordinate j).z ≠ i := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h'
  all_goals
    have he := congrArg Fin.val h'
    simp only [regularTagCoordinate] at he
    omega

private theorem cvqcPrivate6_phaseOnTags_X (j : Fin 9) (v : QState regularTagCount) :
    runLayered cvqcPrivate6_runPhaseOnTags (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered cvqcPrivate6_runPhaseOnTags v) := by
  change apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 (bitFlip (regularTagCoordinate j).x v))) =
    bitFlip (regularTagCoordinate j).x (apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 v)))
  rw [apply1_bitFlip_offWire _ _ _ (cvqcPrivate6_low_high_offData j 1 (by decide)).1,
    apply1_bitFlip_offWire _ _ _ (cvqcPrivate6_low_high_offData j 0 (by decide)).1,
    apply1_bitFlip_offWire _ _ _ (cvqcPrivate6_low_high_offData j 0 (by decide)).1]

private theorem cvqcPrivate6_phaseOnTags_Z (j : Fin 9) (v : QState regularTagCount) :
    runLayered cvqcPrivate6_runPhaseOnTags ((regularTagCoordinate j).signedZ v) =
      (regularTagCoordinate j).signedZ (runLayered cvqcPrivate6_runPhaseOnTags v) := by
  simp only [TagCoordinate.signedZ_eq]
  change apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 _)) =
    bitPhase _ (bitPhase _ (bitFlip _ (apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 v)))))
  have h0 := cvqcPrivate6_low_high_offData j 0 (by decide)
  have h1 := cvqcPrivate6_low_high_offData j 1 (by decide)
  simp only [apply1_bitPhase_offWire _ _ _ h0.1, apply1_bitPhase_offWire _ _ _ h0.2.1,
    apply1_bitFlip_offWire _ _ _ h0.2.2, apply1_bitPhase_offWire _ _ _ h1.1,
    apply1_bitPhase_offWire _ _ _ h1.2.1, apply1_bitFlip_offWire _ _ _ h1.2.2]

/-- Place the retained data and conjugation flag on literal native wires. -/
def retainedDataBasis (n : ℕ) : Layered (regularTagWidth n) :=
  centralFlagBasis n 9 ++ Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit

theorem retainedDataBasis_apply {n : ℕ} (v : RegularPauliBasis n → ℂ) :
    runLayered (retainedDataBasis n) (headedRegularState v) =
      state regularTagCount (fun b a => runLayered retainedDataTagCircuit
        (runLayered cvqcPrivate6_runPhaseOnTags (fun t => regularTagAmplitudes v t a)) b) := by
  have hRun (u w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (u ++ w) x = runLayered w (runLayered u x) := List.foldl_append
  simp only [retainedDataBasis, hRun, cvqcPrivate6_centralFlagBasis_as_selector, headedRegularState_eq_regularTagAmplitudes, run_onSelector]

/-- The represented Pauli X acts on one chosen retained data wire. -/
theorem retainedDataBasis_X {n : ℕ} (j : Fin 9) (v : RegularPauliBasis n → ℂ) :
    runLayered (retainedDataBasis n) (headedRegularState (groupDilationAction (xWord (coordinateMask j)) *ᵥ v)) =
      runLayered (bitFlipWord (retainedDataWire n j)) (runLayered (retainedDataBasis n) (headedRegularState v)) := by
  simp only [retainedDataBasis_apply, retainedDataWire]
  change _ = runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitFlipWord (regularTagCoordinate j).x)) _
  rw [run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [regularTagAmplitudes_X, run_bitFlipWord]
  change runLayered retainedDataTagCircuit
      (runLayered cvqcPrivate6_runPhaseOnTags (bitFlip (regularTagCoordinate j).x (fun t => regularTagAmplitudes v t a))) b = _
  rw [cvqcPrivate6_phaseOnTags_X, retainedDataTagCircuit_X]

/-- The represented Pauli Z acts on one chosen retained data wire in the
physical central-minus sector. -/
theorem retainedDataBasis_Z {n : ℕ} (j : Fin 9) (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v) :
    runLayered (retainedDataBasis n) (headedRegularState (groupDilationAction (zWord (coordinateMask j)) *ᵥ v)) =
      runLayered (bitPhaseWord (retainedDataWire n j)) (runLayered (retainedDataBasis n) (headedRegularState v)) := by
  simp only [retainedDataBasis_apply, retainedDataWire]
  change _ = runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitPhaseWord (regularTagCoordinate j).x)) _
  rw [run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [regularTagAmplitudes_Z v hV, cvqcPrivate6_phaseOnTags_Z, retainedDataTagCircuit_Z, run_bitPhaseWord]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlChart


set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag ExtendedPauli
open scoped Matrix

/-- The original conjugation flag remains available after extracting the nine data bits. -/
def retainedFlagWire (n : ℕ) : Fin (regularTagWidth n) :=
  selectorWire (n + 1) regularTagCount 0

private theorem cvqcPrivate7_flagBitPhase_onSelector (n : ℕ) :
    bitPhaseWord (retainedFlagWire n) =
      Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitPhaseWord 0) := rfl

private theorem cvqcPrivate7_centralFlagZ_eq_retainedFlag (n : ℕ) :
    centralFlagZ n 9 = bitPhaseWord (retainedFlagWire n) := rfl

private theorem cvqcPrivate7_retainedDataTagCircuit_flag (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit (bitPhase 0 v) = bitPhase 0 (runLayered retainedDataTagCircuit v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  apply TagCoordinate.dataChart_phase_offCoordinate
  · intro h
    have he := congrArg Fin.val h
    change 0 = k.val + 1 + 1 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 0 = 9 + (9 + k.val) + 1 + 1 at he
    omega

private def cvqcPrivate7_retainedDataChartTail (n : ℕ) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit

/-- The implemented chart of signed source amplitudes onto literal retained
data and flag wires, preserving the remaining tag and body registers. -/
noncomputable def retainedSignedDataChart (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  (nativeCircuitLinear (cvqcPrivate7_retainedDataChartTail n)).comp (signedNativeChart n)

theorem retainedSignedDataChart_apply {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n v =
      runLayered (retainedDataBasis n) (headedRegularState (minusBasisEmbedding *ᵥ v)) := by
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply, signedNativeChart_apply]
  exact (List.foldl_append ..).symm

theorem retainedSignedDataChart_bornWeight {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (retainedSignedDataChart n v) = bornWeight v := by
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  exact (runLayered_preserves_born_weight _ _).trans (signedNativeChart_bornWeight v)

private theorem cvqcPrivate7_embed_regular_action {n : ℕ} (g : ExtendedPauli 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    groupDilationAction g *ᵥ (minusBasisEmbedding *ᵥ v) =
      minusBasisEmbedding *ᵥ (minusSectorAction g *ᵥ v) := by
  have h := congrArg (fun m => m *ᵥ v) (minusSectorAction_intertwine (A := Qubits n) g)
  exact (Matrix.mulVec_mulVec _ _ _).trans (h.trans (Matrix.mulVec_mulVec _ _ _).symm)

theorem retainedSignedDataChart_X {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (xWord (coordinateMask j)) *ᵥ v) =
      runLayered (bitFlipWord (retainedDataWire n j)) (retainedSignedDataChart n v) := by
  simp only [retainedSignedDataChart_apply, ← cvqcPrivate7_embed_regular_action]
  exact retainedDataBasis_X j (minusBasisEmbedding *ᵥ v)

theorem retainedSignedDataChart_Z {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (zWord (coordinateMask j)) *ᵥ v) =
      runLayered (bitPhaseWord (retainedDataWire n j)) (retainedSignedDataChart n v) := by
  have hV : groupDilationAction (central 9 2) *ᵥ (minusBasisEmbedding *ᵥ v) = -(minusBasisEmbedding *ᵥ v) := by
    rw [cvqcPrivate7_embed_regular_action, minusSectorAction_centralTwo, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  simp only [retainedSignedDataChart_apply, ← cvqcPrivate7_embed_regular_action]
  exact retainedDataBasis_Z j _ hV

theorem retainedSignedDataChart_flag {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (sourceConjugationFlag *ᵥ v) =
      runLayered (bitPhaseWord (retainedFlagWire n)) (retainedSignedDataChart n v) := by
  have hV (w : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
      runLayered (centralFlagBasis n 9) (headedRegularState w) =
        state regularTagCount (fun b a => runLayered ([[.h 1], [.s 0], [.h 0]] : Layered regularTagCount)
          (fun t => regularTagAmplitudes w t a) b) := by
    have hC : centralFlagBasis n 9 =
        Steane.embedCircuit (selectorWire (n + 1) regularTagCount) [[.h 1], [.s 0], [.h 0]] := rfl
    rw [hC, headedRegularState_eq_regularTagAmplitudes, run_onSelector]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rw [← signedNativeChart_flag v, cvqcPrivate7_centralFlagZ_eq_retainedFlag]
  simp only [cvqcPrivate7_retainedDataChartTail, cvqcPrivate7_flagBitPhase_onSelector, signedNativeChart_apply, hV, run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [run_bitPhaseWord, cvqcPrivate7_retainedDataTagCircuit_flag]

private def cvqcPrivate7_nativeBitY {m : ℕ} (i : Fin m) : Layered m :=
  [[.s i], [.s i], [.s i], [.x i], [.s i]]

private theorem cvqcPrivate7_run_nativeBitY {m : ℕ} (i : Fin m) (v : QState m) :
    runLayered (cvqcPrivate7_nativeBitY i) v = Complex.I • bitFlip i (bitPhase i v) := by
  funext b
  have hX (w : QState m) (x : Qubits m) :
      (Instr.x i).apply w x = w (flipAt i x) := congrFun (run_bitFlipWord i w) x
  change (Instr.s i).apply ((Instr.x i).apply
    ((Instr.s i).apply ((Instr.s i).apply ((Instr.s i).apply v)))) b = _
  simp only [nativePhaseGate_run, hX, bitFlip, bitPhase, Pi.smul_apply, smul_eq_mul, flipAt_apply_eq]
  cases b i <;> simp [answerSign]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], neg_mul]

/-- The flag-corrected Y from Section 12.3 is the usual Y on the first
retained data wire and Z on the conjugation flag. -/
def nativeCorrectedY (n : ℕ) (j : Fin 9) : Layered (regularTagWidth n) :=
  cvqcPrivate7_nativeBitY (retainedDataWire n j) ++ bitPhaseWord (retainedFlagWire n)

private theorem cvqcPrivate7_correctedY_logical {A : Type*} [Fintype A] [DecidableEq A] (j : Fin 9)
    (v : MinusBasis 9 A → ℂ) :
    minusSectorAction (yWord (coordinateMask j)) *ᵥ v =
      Complex.I • (sourceConjugationFlag *ᵥ (minusSectorAction (xWord (coordinateMask j)) *ᵥ
        (minusSectorAction (zWord (coordinateMask j)) *ᵥ v))) := by
  have h := congrArg (fun x : MinusBasis 9 A → ℂ => Complex.I • x) (sourceConjugationFlag_product A j v)
  rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul] at h
  exact h.symm

theorem retainedSignedDataChart_correctedY {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (yWord (coordinateMask j)) *ᵥ v) =
      runLayered (nativeCorrectedY n j) (retainedSignedDataChart n v) := by
  rw [cvqcPrivate7_correctedY_logical, map_smul, retainedSignedDataChart_flag, retainedSignedDataChart_X, retainedSignedDataChart_Z]
  have hRun (u w : Layered (regularTagWidth n)) (z : QState (regularTagWidth n)) :
      runLayered (u ++ w) z = runLayered w (runLayered u z) := List.foldl_append
  simp only [nativeCorrectedY, hRun, cvqcPrivate7_run_nativeBitY, Steane.runLayered_smul, run_bitFlipWord, run_bitPhaseWord]

/-- Native Pauli stages in the paper's order X₁, Z₁, …, X₉, Z₉,
then the corrected Y on the first retained qubit. -/
def nativeSourceTwirlWord (n : ℕ) (i : Fin 19) : Layered (regularTagWidth n) :=
  if h : i.val < 18 then
    let j : Fin 9 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then bitFlipWord (retainedDataWire n j) else bitPhaseWord (retainedDataWire n j)
  else nativeCorrectedY n 0

/-- The represented group element corresponding to one of the 19 operators. -/
def sourceTwirlTagElement (i : Fin 19) : ExtendedPauli 9 :=
  if h : i.val < 18 then
    let j : Fin 9 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then xWord (coordinateMask j) else zWord (coordinateMask j)
  else yWord (coordinateMask 0)

theorem retainedSignedDataChart_twirlWord {n : ℕ} (i : Fin 19) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (sourceTwirlTagElement i) *ᵥ v) =
      runLayered (nativeSourceTwirlWord n i) (retainedSignedDataChart n v) := by
  unfold nativeSourceTwirlWord sourceTwirlTagElement
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases hEven : i.val % 2 = 0
    · simp only [hEven, if_true]
      exact retainedSignedDataChart_X _ v
    · simp only [hEven, if_false]
      exact retainedSignedDataChart_Z _ v
  · simp only [h]
    exact retainedSignedDataChart_correctedY _ v

theorem nativeSourceTwirlWord_size (n : ℕ) (i : Fin 19) : numInstr (nativeSourceTwirlWord n i) ≤ 7 := by
  unfold nativeSourceTwirlWord
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases hEven : i.val % 2 = 0
    · simp only [hEven, if_true]
      change 1 ≤ 7
      decide
    · simp only [hEven, if_false]
      change 2 ≤ 7
      decide
  · simp only [h]
    change 7 ≤ 7
    exact le_rfl

/-- The nineteen terms address the corresponding extracted preparation axis. -/
def sourceTwirlCoordinate (i : Fin 19) : Axis × Fin 9 :=
  if h : i.val < 18 then
    (if i.val % 2 = 0 then X else Z, ⟨i.val / 2, by omega⟩)
  else (Y, 0)

theorem sourceTwirlTagElement_eq_axis (i : Fin 19) :
    sourceTwirlTagElement i = pauliAxisWord (sourceTwirlCoordinate i).1 (coordinateMask (sourceTwirlCoordinate i).2) := by
  unfold sourceTwirlTagElement sourceTwirlCoordinate
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases he : i.val % 2 = 0 <;> simp only [he, if_true, if_false] <;> rfl
  · simp only [h]
    rfl

theorem sourceTwirlAxis_isPauli (i : Fin 19) :
    (sourceTwirlCoordinate i).1 ≠ F ∧ (sourceTwirlCoordinate i).1 ≠ G := by
  unfold sourceTwirlCoordinate
  split
  · split
    · exact (by decide : X ≠ F ∧ X ≠ G)
    · exact (by decide : Z ≠ F ∧ Z ≠ G)
  · decide

/-- The physical twirl Word and the tensor operator used by
`sourcePreparationIsometry` represent exactly the same signed action. -/
theorem sourcePreparation_twirlTagMatrix {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 19) :
    let site := sourceTwirlCoordinate i
    sourceAxisSite 9 (MinusBasis 9 (Qubits n)) site.2 site.1 *ₘ sourcePreparationIsometry B anchor =
      sourceCanonicalChart 9 (Qubits n) *ₘ
        (minusSectorAction (sourceTwirlTagElement i) *ₘ sourceSignedDilation B anchor) := by
  let site := sourceTwirlCoordinate i
  let E := sourceCanonicalChart 9 (Qubits n)
  let P := sourceAxisSite 9 (MinusBasis 9 (Qubits n)) site.2 site.1
  let U := minusSectorAction (A := Qubits n) (sourceTwirlTagElement i)
  let V := sourceSignedDilation B anchor
  have h : E *ₘ U = P *ₘ E := by
    have hs := sourceCanonicalChart_coordinate (A := Qubits n) site.1 site.2
    rw [canonicalAxisParity_pauli _ _ (sourceTwirlAxis_isPauli i)] at hs
    exact (congrArg (fun g => E *ₘ minusSectorAction g) (sourceTwirlTagElement_eq_axis i)).trans hs
  change P *ₘ (E *ₘ V) = E *ₘ (U *ₘ V)
  calc
    _ = (P *ₘ E) *ₘ V := (Matrix.mul_assoc _ _ _).symm
    _ = (E *ₘ U) *ₘ V := congrArg (fun M => M *ₘ V) h.symm
    _ = _ := Matrix.mul_assoc _ _ _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlChannels


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private noncomputable def cvqcPrivate8_wordOperator {m : ℕ} (c : Layered m) : Matrix (Qubits m) (Qubits m) ℂ :=
  (nativeCircuitLinear c).toMatrix'

theorem wordOperator_mulVec {m : ℕ} (c : Layered m) (ψ : QState m) :
    cvqcPrivate8_wordOperator c *ᵥ ψ = runLayered c ψ := by
  rw [← Matrix.toLin'_apply, cvqcPrivate8_wordOperator, Matrix.toLin'_toMatrix', nativeCircuitLinear_apply]

private theorem cvqcPrivate8_wordOperator_append {m : ℕ} (a b : Layered m) :
    cvqcPrivate8_wordOperator (a ++ b) = cvqcPrivate8_wordOperator b * cvqcPrivate8_wordOperator a := by
  apply Matrix.mulVec_injective
  funext ψ
  rw [← Matrix.mulVec_mulVec, wordOperator_mulVec, wordOperator_mulVec, wordOperator_mulVec]
  exact List.foldl_append

private theorem cvqcPrivate8_wordOperator_nil (m : ℕ) : cvqcPrivate8_wordOperator ([] : Layered m) = 1 := by
  apply Matrix.mulVec_injective
  funext ψ
  rw [wordOperator_mulVec, Matrix.one_mulVec]
  rfl

/-- A native word acts on density operators by its literal unitary channel. -/
noncomputable def nativeWordChannel {m : ℕ} (c : Layered m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ where
  toFun ρ := cvqcPrivate8_wordOperator c * ρ * (cvqcPrivate8_wordOperator c)ᴴ
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r a := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem nativeWordChannel_append {m : ℕ} (a b : Layered m) :
    nativeWordChannel (a ++ b) = (nativeWordChannel b).comp (nativeWordChannel a) := by
  ext ρ x y
  change (cvqcPrivate8_wordOperator (a ++ b) * ρ * (cvqcPrivate8_wordOperator (a ++ b))ᴴ) x y = _
  simp only [cvqcPrivate8_wordOperator_append, Matrix.conjTranspose_mul, nativeWordChannel, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]

@[simp] theorem nativeWordChannel_nil (m : ℕ) :
    nativeWordChannel ([] : Layered m) = LinearMap.id := by
  ext ρ x y
  change (cvqcPrivate8_wordOperator ([] : Layered m) * ρ * (cvqcPrivate8_wordOperator ([] : Layered m))ᴴ) x y = ρ x y
  simp only [cvqcPrivate8_wordOperator_nil, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem nativeWordChannel_dyad {m : ℕ} (c : Layered m) (u v : QState m) :
    nativeWordChannel c (Matrix.vecMulVec u (star v)) =
      Matrix.vecMulVec (runLayered c u) (star (runLayered c v)) := by
  change cvqcPrivate8_wordOperator c * Matrix.vecMulVec u (star v) * (cvqcPrivate8_wordOperator c)ᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    wordOperator_mulVec, wordOperator_mulVec]

theorem nativeWordChannel_trace {m : ℕ} (c : Layered m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    (nativeWordChannel c ρ).trace = ρ.trace := by
  have h : (cvqcPrivate8_wordOperator c)ᴴ * cvqcPrivate8_wordOperator c = 1 :=
    (⟨[], c, []⟩ : RoundStep m).responseMatrix_unitary []
  change (cvqcPrivate8_wordOperator c * ρ * (cvqcPrivate8_wordOperator c)ᴴ).trace = _
  rw [Matrix.trace_mul_comm (cvqcPrivate8_wordOperator c * ρ), ← Matrix.mul_assoc, h, Matrix.one_mul]


private def cvqcPrivate8_extendedTwirlWord (n j : ℕ) : Layered (regularTagWidth n) :=
  if h : j < 19 then nativeSourceTwirlWord n ⟨j, h⟩ else []

/-- Conjugation by the actual native implementation of the indicated Pauli. -/
noncomputable def nativeTwirlGenerator (n j : ℕ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ]
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  nativeWordChannel (cvqcPrivate8_extendedTwirlWord n j)

/-- The fair coins choose the circuit for one branch of the prefix channel.
The last operator is applied first, as in the order of Section 12.3. -/
def nativeTwirlPrefixWord (n : ℕ) : (k : ℕ) → Qubits k → Layered (regularTagWidth n)
  | 0, _ => []
  | k + 1, r => (if r 0 then cvqcPrivate8_extendedTwirlWord n k else []) ++ nativeTwirlPrefixWord n k (Fin.tail r)

/-- The larger recursion has the same explicit physical Pauli choice
for each successive prefix slot. -/
theorem nativeTwirlPrefixWord_succ (n k : ℕ) (r : Qubits (k+1)) :
    nativeTwirlPrefixWord n (k+1) r =
      (if h : k < 19 then if r 0 then nativeSourceTwirlWord n ⟨k,h⟩ else [] else []) ++
        nativeTwirlPrefixWord n k (Fin.tail r) := by
  cases h : r 0 <;> simp [nativeTwirlPrefixWord,cvqcPrivate8_extendedTwirlWord,h]


private theorem cvqcPrivate8_nativePrefix_coin_cons (n k : ℕ) (b : Bool) (r : Qubits k) :
    nativeTwirlPrefixWord n (k + 1) (controlCons b r) =
      (if b then cvqcPrivate8_extendedTwirlWord n k else []) ++ nativeTwirlPrefixWord n k r := rfl

/-- Independent uniform coins in the native prefix realize exactly the
positive trace-preserving prefix channel in the source expansion. -/
theorem nativeTwirlPrefix_average (n k : ℕ)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ k) • (∑ r : Qubits k, nativeWordChannel (nativeTwirlPrefixWord n k r) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) k ρ := by
  induction k generalizing ρ with
  | zero =>
    let t : Qubits 0 := fun i => i.elim0
    have h : (Finset.univ : Finset (Qubits 0)) = {t} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim i t
    simp only [h, Finset.sum_singleton, nativeTwirlPrefixWord, nativeWordChannel_nil, sourceTwirlPrefix, pow_zero, one_smul]
  | succ k ih =>
    have hSplit :
        (∑ r : Qubits (k + 1), nativeWordChannel (nativeTwirlPrefixWord n (k + 1) r) ρ) =
          ∑ b : Bool, ∑ r : Qubits k, nativeWordChannel (nativeTwirlPrefixWord n (k + 1) (controlCons b r)) ρ := by
      let f (z : Bool × Qubits k) := nativeWordChannel (nativeTwirlPrefixWord n (k + 1) (controlCons z.1 z.2)) ρ
      have hf := Fintype.sum_equiv (controlSplit k).symm f
        (fun r => nativeWordChannel (nativeTwirlPrefixWord n (k + 1) r) ρ) (fun _ => rfl)
      exact hf.symm.trans (Fintype.sum_prod_type f)
    rw [hSplit]
    simp only [cvqcPrivate8_nativePrefix_coin_cons, nativeWordChannel_append, LinearMap.comp_apply, Fintype.sum_bool,
      Bool.false_eq_true, if_false, if_true, nativeWordChannel_nil, LinearMap.id_apply]
    rw [pow_succ', ← smul_smul, smul_add, ih, ih]
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, nativeTwirlGenerator, add_comm]

/-- The plus or minus continuation before applying the fixed prefix.
The prefix ignores the records from the old first response. -/
def nativeTwirlOuterWord (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits j.val) :
    Layered (regularTagWidth n) :=
  (if usePauli then nativeSourceTwirlWord n j else []) ++ nativeTwirlPrefixWord n j.val bits

theorem nativeTwirlOuter_average (n : ℕ) (j : Fin 19) (b : Bool)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j b bits) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) j.val (if b then nativeTwirlGenerator n j.val ρ else ρ) := by
  have h : nativeTwirlGenerator n j.val = nativeWordChannel (nativeSourceTwirlWord n j) := by
    simp only [nativeTwirlGenerator, cvqcPrivate8_extendedTwirlWord, j.isLt, dif_pos]
  cases b <;>
    simp only [nativeTwirlOuterWord, if_false, if_true, Bool.false_eq_true, nativeWordChannel_append,
      LinearMap.comp_apply, nativeWordChannel_nil, LinearMap.id_apply, h, nativeTwirlPrefix_average]

/-- Every source twirl term is the half difference of the two concrete
native channel averages on the retained data chart. -/
theorem nativeSourceTwirlTerm_eq (n : ℕ) (j : Fin 19)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlTerm (nativeTwirlGenerator n) j.val ρ =
      (1 / 2 : ℝ) •
        (((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j false bits) ρ) -
         ((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j true bits) ρ)) := by
  rw [nativeTwirlOuter_average, nativeTwirlOuter_average]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeLabelRotation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeControlledGates NativePauliTag NativeMeasurement
open scoped Matrix

/-- The orientation and clean scratch are distinct from the data. The
same scratch is reused for every controlled operation. -/
abbrev RotationLayout (m : ℕ) := ControlledWordLayout 9 m

/-- Rotate in Bob's basis on flag zero and Alice's basis on flag one.
The flag is restored before copying the observed bit. -/
def conditionalRotation {m : ℕ} (L : RotationLayout m)
    (wordFalse wordTrue : List (Instr 9)) : Layered m :=
  ((bitFlipWord L.control ++ L.circuit wordFalse) ++ bitFlipWord L.control) ++ L.circuit wordTrue

private theorem cvqcPrivate9_run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private theorem cvqcPrivate9_flipAt_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) (x : Qubits m) :
    flipAt i x j = x j := Function.update_of_ne h _ _

private theorem cvqcPrivate9_flipAt_self {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i x i = !(x i) := Function.update_self i _ _

private theorem cvqcPrivate9_flipAt_twice {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [cvqcPrivate9_flipAt_self, cvqcPrivate9_flipAt_self, Bool.not_not]
  · rw [cvqcPrivate9_flipAt_ne h, cvqcPrivate9_flipAt_ne h]

def siteRotation {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) : Layered m :=
  conditionalRotation L (bobAxisWord i w) (aliceAxisWord i w)

theorem siteRotation_valid {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    ∀ l ∈ siteRotation L i w, LayerOk l := by
  intro l hl
  simp only [siteRotation, conditionalRotation, List.mem_append] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact singletonLayers_layerOk [[.x L.control]] l hl
  · exact L.circuit_valid _ _ hl
  · exact singletonLayers_layerOk [[.x L.control]] l hl
  · exact L.circuit_valid _ _ hl

theorem siteRotation_size_le {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    numInstr (siteRotation L i w) ≤ 677 := by
  have hAlice (a : Axis) : (aliceAxisWord i a).length ≤ 4 := by
    have h : sourceAxisExponent a ≤ 3 := by fin_cases a <;> decide
    unfold aliceAxisWord
    split
    · simp
    · simpa using Nat.succ_le_succ h
  have hExtra (a : Axis) (flip : Bool) :
      (aliceAxisWord i a ++ if flip then [Instr.x i] else []).length ≤ 5 := by
    have h := hAlice a
    cases flip <;> simp <;> omega
  have hBob : (bobAxisWord i w).length ≤ 5 := hExtra _ _
  have h₀ := (L.circuit_numInstr_le (bobAxisWord i w)).trans (Nat.mul_le_mul_left 75 hBob)
  have h₁ := (L.circuit_numInstr_le (aliceAxisWord i w)).trans (Nat.mul_le_mul_left 75 (hAlice w))
  have hFlip : numInstr (bitFlipWord L.control) = 1 := rfl
  have hApp (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [siteRotation, conditionalRotation, hApp, hFlip]
  omega

noncomputable def siteBasisMatrix (w : Axis) (b : Bool) : Matrix Bool Bool ℂ :=
  if b then sourceLocalMeasurement w else bobLocalMeasurement w

noncomputable def siteMix {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) : QState m :=
  fun x => apply1 (U (x L.control)) (L.data i) ψ x

private theorem cvqcPrivate9_embedAliceWord {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    (aliceAxisWord i w).map (Steane.embedInstr L.data) = aliceAxisWord (L.data i) w := by
  unfold aliceAxisWord
  split <;> simp [Steane.embedInstr]

private theorem cvqcPrivate9_embedBobWord {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    (bobAxisWord i w).map (Steane.embedInstr L.data) = bobAxisWord (L.data i) w := by
  simp only [bobAxisWord, List.map_append, cvqcPrivate9_embedAliceWord]
  split <;> simp [Steane.embedInstr]

private theorem cvqcPrivate9_run_flip_split {m : ℕ} (i : Fin m) (ψ : QState m) (x : Qubits m) :
    runLayered (bitFlipWord i) ψ x = ψ (flipAt i x) := by
  rw [run_bitFlipWord]
  rfl

private theorem cvqcPrivate9_rotation_prefix_run {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered ((bitFlipWord L.control ++ L.circuit (bobAxisWord i w)) ++ bitFlipWord L.control) ψ x =
      if x L.control then ψ x else apply1 (bobLocalMeasurement w) (L.data i) ψ x := by
  rw [cvqcPrivate9_run_append, cvqcPrivate9_run_flip_split, cvqcPrivate9_run_append,
    ControlledWordLayout.run _ _ _ _ ((cvqcPrivate9_flipAt_ne L.distinct.symm x).trans hZero),
    cvqcPrivate9_flipAt_self, cvqcPrivate9_embedBobWord, bobAxisWord_run]
  have h := apply1_bitFlip_offWire (bobLocalMeasurement w) L.control (L.data i)
    (L.controlOffData i) ψ
  have hEval := congrFun h (flipAt L.control x)
  change apply1 (bobLocalMeasurement w) (L.data i) (bitFlip L.control ψ)
    (flipAt L.control x) =
    apply1 (bobLocalMeasurement w) (L.data i) ψ (flipAt L.control (flipAt L.control x)) at hEval
  rw [cvqcPrivate9_flipAt_twice] at hEval
  rw [run_bitFlipWord]
  cases x L.control
  · exact hEval
  · change ψ (flipAt L.control (flipAt L.control x)) = ψ x
    rw [cvqcPrivate9_flipAt_twice]

/-- Pointwise action of the literal controlled rotation, uniform over every
computational-basis slice of the flag and all spectator registers. -/
theorem siteRotation_run {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered (siteRotation L i w) ψ x = siteMix L i (siteBasisMatrix w) ψ x := by
  have hPrefix (y : Qubits m) (hy : y L.scratch = false) :
      runLayered (bitFlipWord L.control ++ (L.circuit (bobAxisWord i w) ++ bitFlipWord L.control)) ψ y =
        if y L.control then ψ y else apply1 (bobLocalMeasurement w) (L.data i) ψ y := by
    simpa only [List.append_assoc] using cvqcPrivate9_rotation_prefix_run L i w ψ y hy
  unfold siteRotation conditionalRotation
  rw [cvqcPrivate9_run_append, ControlledWordLayout.run _ _ _ _ hZero, cvqcPrivate9_embedAliceWord, aliceAxisWord_run]
  cases hb : x L.control
  · simp [hb, siteBasisMatrix, siteMix, hPrefix _ hZero]
  · simp only [hb, if_true, siteMix, siteBasisMatrix]
    unfold apply1
    apply Finset.sum_congr rfl
    intro z _
    have hc : (Function.update x (L.data i) z) L.control = true :=
      (Function.update_of_ne (L.controlOffData i) z x).trans hb
    have hs : (Function.update x (L.data i) z) L.scratch = false :=
      (Function.update_of_ne (L.scratchOffData i) z x).trans hZero
    rw [cvqcPrivate9_rotation_prefix_run _ _ _ _ _ hs, hc]
    simp

private theorem cvqcPrivate9_siteMix_clean {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) (j : Fin m) (hj : j ≠ L.data i)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    siteMix L i U ψ x = 0 := by
  unfold siteMix apply1
  apply Finset.sum_eq_zero
  intro b _
  rw [hClean _ ((Function.update_of_ne hj b x).trans hx), mul_zero]

theorem siteRotation_scratch_clean {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0)
    (x : Qubits m) (hx : x L.scratch = true) :
    runLayered (siteRotation L i w) ψ x = 0 := by
  have hFlip (φ : QState m) (hφ : ∀ y, y L.scratch = true → φ y = 0) :
      ∀ y, y L.scratch = true → runLayered (bitFlipWord L.control) φ y = 0 := by
    intro y hy
    rw [cvqcPrivate9_run_flip_split]
    exact hφ _ ((cvqcPrivate9_flipAt_ne L.distinct.symm y).trans hy)
  unfold siteRotation conditionalRotation
  simp only [cvqcPrivate9_run_append]
  exact ControlledWordLayout.clean _ _ _ (hFlip _ (ControlledWordLayout.clean _ _ _ (hFlip _ hClean))) x hx

theorem siteRotation_eq_mix {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0) :
    runLayered (siteRotation L i w) ψ = siteMix L i (siteBasisMatrix w) ψ := by
  funext x
  cases hx : x L.scratch
  · exact siteRotation_run L i w ψ x hx
  · rw [siteRotation_scratch_clean L i w ψ hClean x hx,
      cvqcPrivate9_siteMix_clean L i _ ψ _ (L.scratchOffData i) hClean x hx]

private theorem cvqcPrivate9_siteMix_mul {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix L i U (siteMix L i V ψ) = siteMix L i (fun b => U b * V b) ψ := by
  funext x
  simp only [siteMix, apply1, Function.update_of_ne (L.controlOffData i), Function.update_self,
    Function.update_idem, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate9_siteMix_identity {m : ℕ} (L : RotationLayout m) (i : Fin 9) (ψ : QState m) :
    siteMix L i (fun _ => 1) ψ = ψ := by
  funext x
  simp [siteMix, apply1, Matrix.one_apply]

noncomputable def siteEffect (w : Axis) (b v : Bool) : Matrix Bool Bool ℂ :=
  if b then (sourceTagState (w, v)).map star else sourceTagState (w, v)

theorem siteBasisMatrix_dyad (w : Axis) (b v : Bool) :
    Matrix.vecMulVec (star (siteBasisMatrix w b v)) (siteBasisMatrix w b v) = siteEffect w b v := by
  cases b
  · exact bobLocalMeasurement_dyad w v
  · rw [show siteEffect w true v = (sourceTagState (w, v)).map star from rfl,
      ← sourceLocalMeasurement_dyad]
    ext x y
    simp [siteBasisMatrix, Matrix.vecMulVec_apply]

private theorem cvqcPrivate9_siteEffect_sum (w : Axis) (b : Bool) :
    siteEffect w b false + siteEffect w b true = 1 := by
  have h : sourceTagState (w, false) + sourceTagState (w, true) = 1 := by
    rw [sourceTagState_formula, sourceTagState_formula]
    simp
    module
  cases b
  · exact h
  · ext x y
    have he := congrArg (fun a : Matrix Bool Bool ℂ => star (a x y)) h
    simpa [siteEffect, Matrix.one_apply, apply_ite] using he

private theorem cvqcPrivate9_siteBasis_unitary (w : Axis) (b : Bool) :
    (siteBasisMatrix w b)ᴴ * siteBasisMatrix w b = 1 := by
  rw [← cvqcPrivate9_siteEffect_sum w b, ← siteBasisMatrix_dyad, ← siteBasisMatrix_dyad]
  ext x y
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, add_comm]

/-- The actual inverse word implements the conjugate-transposed
single-site rotation and returns the common scratch clean. -/
theorem siteRotation_inverse {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0) :
    runLayered (inverseNativeCircuit (siteRotation L i w)) ψ =
      siteMix L i (fun b => (siteBasisMatrix w b)ᴴ) ψ := by
  let φ := siteMix L i (fun b => (siteBasisMatrix w b)ᴴ) ψ
  have hφ : ∀ x, x L.scratch = true → φ x = 0 :=
    cvqcPrivate9_siteMix_clean L i _ ψ _ (L.scratchOffData i) hClean
  have hF : runLayered (siteRotation L i w) φ = ψ := by
    rw [siteRotation_eq_mix L i w φ hφ]
    unfold φ
    rw [cvqcPrivate9_siteMix_mul]
    have hU : (fun b => siteBasisMatrix w b * (siteBasisMatrix w b)ᴴ) = fun _ => 1 := by
      funext b
      exact mul_eq_one_comm.mp (cvqcPrivate9_siteBasis_unitary w b)
    rw [hU, cvqcPrivate9_siteMix_identity]
  nth_rewrite 1 [← hF]
  exact inverseNativeCircuit_run _ _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeLabelMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The new classical answer occupies a clean nine-bit bank outside the data,
flag and common rotation scratch. -/
structure LabelLayout (m : ℕ) where
  rotation : RotationLayout m
  report : Fin 9 ↪ Fin m
  reportOffData : ∀ i j, report i ≠ rotation.data j
  reportOffFlag : ∀ i, report i ≠ rotation.control
  reportOffScratch : ∀ i, report i ≠ rotation.scratch

private theorem cvqcPrivate10_run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private def cvqcPrivate10_copySite {m : ℕ} (L : LabelLayout m) (i : Fin 9) : Layered m :=
  [[.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm]]

/-- Rotate, copy the computational basis bit, and restore the measured basis.
The gate sequence retains coherence until the fresh answer is measured. -/
def siteInstrument {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis) : Layered m :=
  (siteRotation L.rotation i w ++ cvqcPrivate10_copySite L i) ++ inverseNativeCircuit (siteRotation L.rotation i w)

private theorem cvqcPrivate10_copySite_run {m : ℕ} (L : LabelLayout m) (i : Fin 9) (ψ : QState m)
    (x : Qubits m) :
    runLayered (cvqcPrivate10_copySite L i) ψ x =
      ψ (Function.update x (L.report i) (xor (x (L.report i)) (x (L.rotation.data i)))) := rfl

private theorem cvqcPrivate10_copySite_select {m : ℕ} (L : LabelLayout m) (i : Fin 9) (ψ : QState m)
    (hClean : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) :
    runLayered (cvqcPrivate10_copySite L i) ψ x =
      if x (L.report i) = x (L.rotation.data i) then ψ (Function.update x (L.report i) false) else 0 := by
  rw [cvqcPrivate10_copySite_run]
  cases x (L.report i) <;> cases x (L.rotation.data i) <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;>
    exact hClean _ (Function.update_self _ _ _)

/-- Exact unnormalized amplitude of the coherent one-site instrument, including
the old flag and arbitrary other data or memory wires. -/
theorem siteInstrument_run {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) :
    runLayered (siteInstrument L i w) ψ x =
      siteMix L.rotation i (fun b => siteEffect w b (x (L.report i))) ψ
        (Function.update x (L.report i) false) := by
  unfold siteInstrument
  simp only [cvqcPrivate10_run_append]
  let φ := runLayered (siteRotation L.rotation i w) ψ
  have hφ : ∀ y, y L.rotation.scratch = true → runLayered (cvqcPrivate10_copySite L i) φ y = 0 := by
    intro y hy
    rw [cvqcPrivate10_copySite_run]
    exact siteRotation_scratch_clean _ _ _ _ hScratch _
      ((Function.update_of_ne (L.reportOffScratch i).symm _ _).trans hy)
  rw [siteRotation_inverse _ _ _ _ hφ]
  have hφReport : ∀ y, y (L.report i) = true → φ y = 0 := by
    intro y hy
    rw [show φ = siteMix L.rotation i (siteBasisMatrix w) ψ from siteRotation_eq_mix _ _ _ _ hScratch]
    unfold siteMix apply1
    apply Finset.sum_eq_zero
    intro z _
    rw [hReport _ ((Function.update_of_ne (L.reportOffData i i) _ _).trans hy), mul_zero]
  unfold siteMix apply1
  rw [Finset.sum_eq_single (x (L.report i))]
  · rw [cvqcPrivate10_copySite_select _ _ _ hφReport, Function.update_of_ne (L.reportOffData i i),
      Function.update_self]
    simp only [if_true]
    rw [show φ = siteMix L.rotation i (siteBasisMatrix w) ψ from siteRotation_eq_mix _ _ _ _ hScratch]
    unfold siteMix apply1
    simp only [Function.update_of_ne (L.reportOffFlag i).symm,
      Function.update_of_ne (L.rotation.controlOffData i),
      Function.update_of_ne (L.reportOffData i i).symm, Function.update_self,
      Matrix.conjTranspose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Function.update_comm (L.reportOffData i i).symm (x (L.report i)) false x,
      Function.update_idem]
    rw [← siteBasisMatrix_dyad]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc]
  · intro z _ hz
    rw [cvqcPrivate10_copySite_select _ _ _ hφReport, Function.update_of_ne (L.reportOffData i i),
      Function.update_self, if_neg (Ne.symm hz), mul_zero]
  · simp

private theorem cvqcPrivate10_siteInstrument_clean_other {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0)
    (j : Fin m) (h₁ : j ≠ L.report i) (h₂ : j ≠ L.rotation.data i)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    runLayered (siteInstrument L i w) ψ x = 0 := by
  rw [siteInstrument_run _ _ _ _ hScratch hReport]
  unfold siteMix apply1
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hClean _ ((Function.update_of_ne h₂ b _).trans ((Function.update_of_ne h₁ false x).trans hx)),
    mul_zero]

private def cvqcPrivate10_measureSites {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: l => cvqcPrivate10_measureSites L axes l ++ siteInstrument L i (axes i)

private theorem cvqcPrivate10_measureSites_clean {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (l : List (Fin 9)) (hl : l.Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) :
    let v := runLayered (cvqcPrivate10_measureSites L axes l) ψ
    (∀ x, x L.rotation.scratch = true → v x = 0) ∧
    (∀ j ∉ l, ∀ x, x (L.report j) = true → v x = 0) := by
  induction l with
  | nil => exact ⟨hScratch, fun j _ => hReport j⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hScratch', hReport'⟩ := ih hl
    dsimp only [cvqcPrivate10_measureSites]
    rw [cvqcPrivate10_run_append]
    constructor
    · exact cvqcPrivate10_siteInstrument_clean_other _ _ _ _ hScratch' (hReport' i hi) _
        (L.reportOffScratch i).symm (L.rotation.scratchOffData i) hScratch'
    · intro j hj
      have hj' : j ∉ l := fun h => hj (List.mem_cons_of_mem i h)
      have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      exact cvqcPrivate10_siteInstrument_clean_other _ _ _ _ hScratch' (hReport' i hi) _
        (fun h => hji (L.report.injective h)) (L.reportOffData j i) (hReport' j hj')

private noncomputable def cvqcPrivate10_clearSites (l : List (Fin 9)) (v : Qubits 9) : Qubits 9 :=
  fun i => if i ∈ l then false else v i

noncomputable def reportSlice {m : ℕ} (L : LabelLayout m) (v : Qubits 9) (ψ : QState m) :
    QState m := fun x => ψ (Steane.replaceBits L.report x v)

private theorem cvqcPrivate10_outsideReport_control {m : ℕ} (L : LabelLayout m) :
    L.rotation.control ∉ Set.range L.report := fun ⟨i, h⟩ => L.reportOffFlag i h

private theorem cvqcPrivate10_outsideReport_data {m : ℕ} (L : LabelLayout m) (i : Fin 9) :
    L.rotation.data i ∉ Set.range L.report := fun ⟨j, h⟩ => L.reportOffData j i h

private theorem cvqcPrivate10_replaceReport_update_report {m : ℕ} (L : LabelLayout m) (x : Qubits m)
    (v : Qubits 9) (i : Fin 9) (b : Bool) :
    Function.update (Steane.replaceBits L.report x v) (L.report i) b =
      Steane.replaceBits L.report x (Function.update v i b) := by
  funext y
  by_cases h : y ∈ Set.range L.report
  · obtain ⟨j, rfl⟩ := h
    rw [Steane.replaceBits_inside]
    by_cases hji : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun e => hji (L.report.injective e)), Function.update_of_ne hji,
        Steane.replaceBits_inside]
  · rw [Function.update_of_ne (fun e => h ⟨i, e.symm⟩),
      Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]

private theorem cvqcPrivate10_replaceReport_update_data {m : ℕ} (L : LabelLayout m) (x : Qubits m)
    (v : Qubits 9) (i : Fin 9) (b : Bool) :
    Function.update (Steane.replaceBits L.report x v) (L.rotation.data i) b =
      Steane.replaceBits L.report (Function.update x (L.rotation.data i) b) v := by
  funext y
  by_cases h : y ∈ Set.range L.report
  · obtain ⟨j, rfl⟩ := h
    rw [Function.update_of_ne (L.reportOffData j i), Steane.replaceBits_inside, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h]
    by_cases hy : y = L.rotation.data i
    · subst y
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hy, Function.update_of_ne hy, Steane.replaceBits_outside _ _ _ _ h]

private theorem cvqcPrivate10_instrument_slice {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (siteInstrument L i w) ψ) =
      siteMix L.rotation i (fun b => siteEffect w b (v i))
        (reportSlice L (Function.update v i false) ψ) := by
  funext x
  unfold reportSlice
  rw [siteInstrument_run _ _ _ _ hScratch hReport, Steane.replaceBits_inside, cvqcPrivate10_replaceReport_update_report]
  simp only [siteMix, apply1,
    Steane.replaceBits_outside _ _ _ _ (cvqcPrivate10_outsideReport_control L),
    Steane.replaceBits_outside _ _ _ _ (cvqcPrivate10_outsideReport_data L i), cvqcPrivate10_replaceReport_update_data]

/-- Apply the local projectors for a prescribed answer to a physical
amplitude, leaving all coordinates outside the data untouched. -/
noncomputable def applySiteEffects {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) : List (Fin 9) → QState m
  | [] => ψ
  | i :: l => siteMix L i (fun b => siteEffect (axes i) b (v i)) (applySiteEffects L axes v ψ l)

private theorem cvqcPrivate10_applySiteEffects_congr {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v u : Qubits 9) (ψ : QState m) (l : List (Fin 9)) (h : ∀ j ∈ l, v j = u j) :
    applySiteEffects L axes v ψ l = applySiteEffects L axes u ψ l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [applySiteEffects, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

private theorem cvqcPrivate10_measureSites_slice {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (l : List (Fin 9)) (hl : l.Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (cvqcPrivate10_measureSites L axes l) ψ) =
      applySiteEffects L.rotation axes v (reportSlice L (cvqcPrivate10_clearSites l v) ψ) l := by
  induction l generalizing v with
  | nil =>
    have h : cvqcPrivate10_clearSites [] v = v := by funext i; simp [cvqcPrivate10_clearSites]
    rw [h]
    rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hScratch', hReport'⟩ := cvqcPrivate10_measureSites_clean L axes l hl ψ hScratch hReport
    simp only [cvqcPrivate10_measureSites, cvqcPrivate10_run_append, applySiteEffects]
    rw [cvqcPrivate10_instrument_slice _ _ _ _ hScratch' (hReport' i hi), ih hl]
    have hAgree (j : Fin 9) (hj : j ∈ l) : Function.update v i false j = v j := by
      exact Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
    rw [cvqcPrivate10_applySiteEffects_congr _ _ _ v _ l hAgree]
    congr 3
    funext j
    by_cases hji : j = i
    · subst j
      simp [cvqcPrivate10_clearSites]
    · simp [cvqcPrivate10_clearSites, hji]

/-- The literal native circuit for the nine-site projective source measurement. -/
def reconstructionCircuit {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) : Layered m :=
  cvqcPrivate10_measureSites L axes (List.finRange 9)

/-- The full reconstruction word lifts unchanged when its data, flag,
scratch and report wires retain their roles in a wider history. -/
theorem reconstructionCircuit_place {m n : ℕ} (e : Fin m ↪ Fin n) (A : LabelLayout m) (B : LabelLayout n)
    (hData : ∀ i, e (A.rotation.data i) = B.rotation.data i)
    (hFlag : e A.rotation.control = B.rotation.control) (hScratch : e A.rotation.scratch = B.rotation.scratch)
    (hReport : ∀ i, e (A.report i) = B.report i) (axes : Fin 9 → Axis) :
    reconstructionCircuit B axes = Steane.embedCircuit e (reconstructionCircuit A axes) := by
  have hWord (w : List (Instr 9)) : B.rotation.circuit w = Steane.embedCircuit e (A.rotation.circuit w) := by
    have hIdentity : Steane.embedInstr (Function.Embedding.refl (Fin 9)) = id := by
      funext g
      cases g <;> rfl
    have h := A.rotation.circuit_place B.rotation (Function.Embedding.refl _) e
      (fun i => (hData i).symm) hFlag.symm hScratch.symm w
    simpa only [hIdentity,List.map_id_fun,id] using h
  have hFlip : NativePauliTag.bitFlipWord B.rotation.control =
      Steane.embedCircuit e (NativePauliTag.bitFlipWord A.rotation.control) := by
    change [[Instr.x B.rotation.control]] = [[Instr.x (e A.rotation.control)]]
    rw [hFlag]
  have hSite (i : Fin 9) : siteInstrument B i (axes i) = Steane.embedCircuit e (siteInstrument A i (axes i)) := by
    have hRotate : siteRotation B.rotation i (axes i) = Steane.embedCircuit e (siteRotation A.rotation i (axes i)) := by
      simp only [siteRotation,conditionalRotation,hWord,hFlip,native_embedCircuit_append]
    have hCopy : cvqcPrivate10_copySite B i = Steane.embedCircuit e (cvqcPrivate10_copySite A i) := by
      simp only [cvqcPrivate10_copySite,Steane.embedCircuit,List.map_cons,List.map_nil,Steane.embedInstr,hData,hReport]
    simp only [siteInstrument,hRotate,hCopy,inverseNativeCircuit_embed,native_embedCircuit_append]
  unfold reconstructionCircuit
  induction List.finRange 9 with
  | nil => rfl
  | cons i sites ih =>
    simp only [cvqcPrivate10_measureSites,ih,hSite,native_embedCircuit_append]

theorem reconstructionCircuit_valid {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    ∀ l ∈ reconstructionCircuit L axes, LayerOk l := by
  unfold reconstructionCircuit
  generalize List.finRange 9 = sites
  induction sites with
  | nil => simp [cvqcPrivate10_measureSites]
  | cons i sites ih =>
    intro l h
    simp only [cvqcPrivate10_measureSites, siteInstrument, List.mem_append] at h
    rcases h with h | ((h | h) | h)
    · exact ih l h
    · exact siteRotation_valid _ _ _ _ h
    · have he : l = [.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm] := by
        simpa [cvqcPrivate10_copySite] using h
      subst l
      exact singletonLayers_layerOk [[.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm]] _
        (by simp [singletonLayers])
    · exact inverseNativeCircuit_layerOk _ _ h

theorem reconstructionCircuit_size_le {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    numInstr (reconstructionCircuit L axes) ≤ 48753 := by
  have hApp (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hSite (i : Fin 9) : numInstr (siteInstrument L i (axes i)) ≤ 5417 := by
    have h := siteRotation_size_le L.rotation i (axes i)
    have hInv := inverseNativeCircuit_numInstr_le (siteRotation L.rotation i (axes i))
    have hCopy : numInstr (cvqcPrivate10_copySite L i) = 1 := rfl
    simp only [siteInstrument, hApp, hCopy]
    omega
  have hSites (sites : List (Fin 9)) : numInstr (cvqcPrivate10_measureSites L axes sites) ≤ 5417 * sites.length := by
    induction sites with
    | nil => simp [cvqcPrivate10_measureSites, numInstr]
    | cons i sites h =>
      simp only [cvqcPrivate10_measureSites, hApp, List.length_cons]
      have hi := hSite i
      omega
  exact (hSites _).trans (by decide)

/-- Computing and retaining a fresh label produces the exact nine local
projectors on the input slice with all report bits zero. -/
theorem reconstructionCircuit_slice {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (reconstructionCircuit L axes) ψ) =
      applySiteEffects L.rotation axes v (reportSlice L (fun _ => false) ψ) (List.finRange 9) := by
  rw [reconstructionCircuit, cvqcPrivate10_measureSites_slice _ _ _ (List.nodup_finRange _) _ hScratch hReport]
  have h : cvqcPrivate10_clearSites (List.finRange 9) v = fun _ => false := by
    funext i
    simp [cvqcPrivate10_clearSites]
  rw [h]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlCpa


set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Matrix

private noncomputable def cvqcPrivate11_readoutDiagonal {m : ℕ} (answer : Fin m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] ℝ where
  toFun ρ := ∑ x : Qubits m, if x answer then (ρ x x).re else 0
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases x answer <;> simp
  map_smul' r a := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases x answer <;> simp [Complex.real_smul]

/-- Accepting the output bit of a literal native circuit is a real-linear
functional on its incoming density operator. -/
noncomputable def nativeWordReadout {m : ℕ} (c : Layered m) (answer : Fin m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] ℝ :=
  (cvqcPrivate11_readoutDiagonal answer).comp (nativeWordChannel c)

theorem nativeWordReadout_append {m : ℕ} (a b : Layered m) (answer : Fin m) :
    nativeWordReadout (a ++ b) answer = (nativeWordReadout b answer).comp (nativeWordChannel a) := by
  rw [nativeWordReadout, nativeWordChannel_append, ← LinearMap.comp_assoc]
  rfl

theorem nativeWordReadout_dyad {m : ℕ} (c : Layered m) (answer : Fin m) (v : QState m) :
    nativeWordReadout c answer (Matrix.vecMulVec v (star v)) =
      ∑ x : Qubits m, if x answer then ‖runLayered c v x‖ ^ 2 else 0 := by
  simp only [nativeWordReadout, LinearMap.comp_apply, nativeWordChannel_dyad]
  unfold cvqcPrivate11_readoutDiagonal
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x answer = true
  · simp only [h, if_true, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp only [h, Bool.false_eq_true, if_false]

private def cvqcPrivate11_retainedContinuation {n : ℕ} (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c

/-- Aggregate every original first response while keeping the full native
data, flag and residual state after the implemented extraction. -/
noncomputable def physicalRetainedSourceDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  let ℓ := Question.frameWidth 9
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    let v := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ r)
    Matrix.vecMulVec v (star v)

/-- The direct packet circuit for a continuation of the retained native
extraction. It never reads the decoded first response or the secret key. -/
def nativeRetainedSourcePacket {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :=
  nativeDephasingPacket first B prep anchor (cvqcPrivate11_retainedContinuation c) answer 2 false

private theorem cvqcPrivate11_retainedContinuation_apply {n : ℕ} (c : Layered (regularTagWidth n))
    (v : ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (cvqcPrivate11_retainedContinuation c) (signedNativeChart n v) = runLayered c (retainedSignedDataChart n v) := by
  have hRun : runLayered (cvqcPrivate11_retainedContinuation c) (signedNativeChart n v) =
      runLayered c (runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit)
        (signedNativeChart n v)) := List.foldl_append
  rw [hRun]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rfl

theorem nativeRetainedSourcePacket_value {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :
    (nativeRetainedSourcePacket first B prep anchor c answer).encryptedPacketValue S κ L
        (Question.frameWidth 9) (q.fixedCode (Question.frameWidth 9)) =
      nativeWordReadout c answer (physicalRetainedSourceDensity S κ L first B prep anchor q) := by
  let w := cvqcPrivate11_retainedContinuation c
  let D := dephasingPacketDetector B anchor 0 (nativeSignedDetector w answer) 2 false
  let e := regularTagInputWire n
  let T := nativeRetainedSourcePacket first B prep anchor c answer
  have hRealize : RealizesSourceDetector first prep D T :=
    nativeEventPacketTest_realizes first prep e (nativeDephasingReadoutWord B anchor 2 false w) answer D
      (nativeDephasingReadoutWord_value B anchor w answer 2 false)
  rw [← sourceDetectorValue_eq_packet S κ L first prep D T hRealize]
  simp only [sourceDetectorValue, physicalRetainedSourceDensity, map_sum, nativeWordReadout_dyad,
    dephasingEnsembleWeight]
  refine Finset.sum_congr rfl fun r _ => ?_
  let ℓ := Question.frameWidth 9
  let ψ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n)) r
  let v := sourceSignedDilation B anchor *ᵥ ψ
  have hD : D ψ = nativeSignedDetector w answer v := by
    simp only [D, dephasingPacketDetector, Bool.false_eq_true, if_false, dephasingInputDetectors]
    rfl
  rw [hD]
  unfold bornWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  have hEval : (nativeSignedDetector w answer v) x =
      if x answer then runLayered w (signedNativeChart n v) x else 0 := by
    simp only [nativeSignedDetector, LinearMap.comp_apply, nativeCircuitLinear_apply]
    rfl
  rw [hEval, cvqcPrivate11_retainedContinuation_apply]
  cases x answer <;> simp [v, ψ, ℓ]

/-- On the retained physical source, the same concrete native continuation
has indistinguishable acceptance for any two framed first questions. -/
theorem nativeRetainedSource_hiding {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q p : Question 9)
    (hq : q.jointSize ≤ 3) (hp : p.jointSize ≤ 3) (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |nativeWordReadout c answer
      (physicalRetainedSourceDensity S κ L first B prep anchor q -
       physicalRetainedSourceDensity S κ L first B prep anchor p)| ≤ η := by
  let ℓ := Question.frameWidth 9
  let s (b : Bool) := if b then p.fixedCode ℓ else q.fixedCode ℓ
  have hLen (b : Bool) : (s b).length = ℓ := by
    cases b
    · exact sourceQuestion_frame_length q hq
    · exact sourceQuestion_frame_length p hp
  have hPayload (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (s b) (List.ofFn e)).length ≤ N :=
    hCap g e (s b) (hLen b)
  rw [map_sub, ← nativeRetainedSourcePacket_value S κ L first B prep anchor q c answer,
    ← nativeRetainedSourcePacket_value S κ L first B prep anchor p c answer]
  exact (nativeRetainedSourcePacket first B prep anchor c answer).encryptedPacketValue_hiding
    S κ L ℓ K N s hLen hPayload σ η hSize hSecure

private theorem cvqcPrivate11_abs_fairAverage_le {k : ℕ} (f : Qubits k → ℝ) (η : ℝ)
    (h : ∀ r, |f r| ≤ η) : |((1 / 2 : ℝ) ^ k) * ∑ r, f r| ≤ η := by
  have hz : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hNorm : ((1 / 2 : ℝ) ^ k) * (Fintype.card (Qubits k) : ℝ) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  calc
    _ = ((1 / 2 : ℝ) ^ k) * |∑ r, f r| := by rw [abs_mul, abs_of_nonneg hz]
    _ ≤ ((1 / 2 : ℝ) ^ k) * ∑ r, |f r| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hz
    _ ≤ ((1 / 2 : ℝ) ^ k) * ∑ _ : Qubits k, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h r) hz
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hNorm, one_mul]

/-- A comparison for each physical coin branch bounds the corresponding
half difference in the nineteen-term twirl. -/
theorem nativeTwirlReadoutGap_le {n : ℕ} (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (j : Fin 19) (η : ℝ) (Δ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hBranch : ∀ (b : Bool) (bits : Qubits j.val),
      |nativeWordReadout (nativeTwirlOuterWord n j b bits ++ c) answer Δ| ≤ η) :
    |nativeWordReadout c answer (sourceTwirlTerm (nativeTwirlGenerator n) j.val Δ)| ≤ η := by
  let P (b : Bool) := ((1 / 2 : ℝ) ^ j.val) *
    ∑ bits : Qubits j.val, nativeWordReadout (nativeTwirlOuterWord n j b bits ++ c) answer Δ
  have hP (b : Bool) : |P b| ≤ η := cvqcPrivate11_abs_fairAverage_le _ _ (hBranch b)
  rw [nativeSourceTwirlTerm_eq]
  simp only [map_smul, map_sub, map_sum, smul_eq_mul]
  have hRead (b : Bool) (r : Qubits j.val) :
      (nativeWordReadout c answer) ((nativeWordChannel (nativeTwirlOuterWord n j b r)) Δ) =
        nativeWordReadout (nativeTwirlOuterWord n j b r ++ c) answer Δ := by
    rw [nativeWordReadout_append, LinearMap.comp_apply]
  simp only [hRead]
  change |(1 / 2 : ℝ) * (P false - P true)| ≤ η
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (|P false| + |P true|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (η + η) := by gcongr <;> exact hP _
    _ = _ := by ring

/-- The native implementation of the thirty-nine source comparisons
bounds the outcome-forgotten residual after any native continuation. -/
theorem nativeTwirlHidingResidual_le {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (requested reference : Question 9) (alternate : Fin 19 → Question 9)
    (hRequested : requested.jointSize ≤ 3) (hReference : reference.jointSize ≤ 3)
    (hAlternate : ∀ j, (alternate j).jointSize ≤ 3)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSizeReq : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: requested.fixedCode (Question.frameWidth 9) ++ reference.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSizeAlt : ∀ (j : Fin 19) (b : Bool) (bits : Qubits j.val),
      (((nativeRetainedSourcePacket first B prep anchor (nativeTwirlOuterWord n j b bits ++ c) answer).cpaProver K N
        (true :: reference.fixedCode (Question.frameWidth 9) ++ (alternate j).fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
    |nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
      ∑ j : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) j.val (sourceDensity reference - sourceDensity (alternate j)))| ≤ 20 * η := by
  let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
  apply source_hiding_residual_bound (nativeWordReadout c answer)
    (fun j => sourceTwirlTerm (nativeTwirlGenerator n) j.val) (sourceDensity requested) (sourceDensity reference)
    (fun j => sourceDensity (alternate j)) η
  · exact nativeRetainedSource_hiding S κ L K N first B prep anchor requested reference
      hRequested hReference c answer σ η hCap hSizeReq hSecure
  · intro j
    apply nativeTwirlReadoutGap_le
    intro b bits
    exact nativeRetainedSource_hiding S κ L K N first B prep anchor reference (alternate j)
      hReference (hAlternate j) (nativeTwirlOuterWord n j b bits ++ c) answer σ η hCap
      (hSizeAlt j b bits) hSecure

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDefectFlag


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag NativeMeasurement
open scoped Matrix

/-- The clean match flag and its scratch are disjoint from the rotated sites.
The orientation bit remains a control through the entire instrument. -/
structure DefectLayout (m : ℕ) where
  rotation : RotationLayout m
  matcher : NativeLiteralMatch.Layout m
  flagOffData : ∀ i, matcher.target ≠ rotation.data i
  flagOffControl : matcher.target ≠ rotation.control
  flagOffScratch : matcher.target ≠ rotation.scratch
  zeroOffData : ∀ i, matcher.zero ≠ rotation.data i
  flagsOffData : ∀ a i, matcher.flags a ≠ rotation.data i

private theorem cvqcPrivate12_run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private def cvqcPrivate12_rotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: is => cvqcPrivate12_rotateSites R axes is ++ siteRotation R i (axes i)

private def cvqcPrivate12_unrotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: is => inverseNativeCircuit (siteRotation R i (axes i)) ++ cvqcPrivate12_unrotateSites R axes is

private theorem cvqcPrivate12_siteMix_zero_track {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (wire : Fin m) (hWire : wire ≠ R.data i)
    (ψ : QState m) (hClean : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → siteMix R i U ψ x = 0 := by
  intro x hx
  unfold siteMix apply1
  apply Finset.sum_eq_zero
  intro b _
  rw [hClean _ ((Function.update_of_ne hWire b x).trans hx), mul_zero]

private theorem cvqcPrivate12_rotateSites_scratch_clean {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0) :
    ∀ x, x R.scratch = true → runLayered (cvqcPrivate12_rotateSites R axes sites) ψ x = 0 := by
  induction sites with
  | nil => exact hScratch
  | cons i sites ih =>
    simpa only [cvqcPrivate12_rotateSites, cvqcPrivate12_run_append] using siteRotation_scratch_clean R i (axes i) _ ih

private theorem cvqcPrivate12_rotateSites_zero_track {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (wire : Fin m) (hWire : ∀ i, wire ≠ R.data i)
    (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0)
    (hWireZero : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → runLayered (cvqcPrivate12_rotateSites R axes sites) ψ x = 0 := by
  induction sites with
  | nil => exact hWireZero
  | cons i sites ih =>
    have hs := cvqcPrivate12_rotateSites_scratch_clean R axes sites ψ hScratch
    simp only [cvqcPrivate12_rotateSites, cvqcPrivate12_run_append, siteRotation_eq_mix R i (axes i) _ hs]
    exact cvqcPrivate12_siteMix_zero_track R i _ wire (hWire i) _ ih

private theorem cvqcPrivate12_unrotateSites_rotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ : QState m) :
    runLayered (cvqcPrivate12_unrotateSites R axes sites) (runLayered (cvqcPrivate12_rotateSites R axes sites) ψ) = ψ := by
  induction sites with
  | nil => rfl
  | cons i sites ih =>
    simp only [cvqcPrivate12_rotateSites, cvqcPrivate12_unrotateSites, cvqcPrivate12_run_append, inverseNativeCircuit_run, ih]

private noncomputable def cvqcPrivate12_setTrack {m : ℕ} (wire : Fin m) (b : Bool) (ψ : QState m) : QState m :=
  fun x => ψ (Function.update x wire b)

private theorem cvqcPrivate12_siteMix_setTrack {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (wire : Fin m) (hData : wire ≠ R.data i) (hControl : wire ≠ R.control)
    (b : Bool) (ψ : QState m) :
    siteMix R i U (cvqcPrivate12_setTrack wire b ψ) = cvqcPrivate12_setTrack wire b (siteMix R i U ψ) := by
  funext x
  simp only [siteMix, apply1, cvqcPrivate12_setTrack, Function.update_of_ne hControl.symm, Function.update_of_ne hData.symm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm hData.symm]

private theorem cvqcPrivate12_unrotateSites_setTrack {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (wire : Fin m) (hData : ∀ i, wire ≠ R.data i)
    (hControl : wire ≠ R.control) (hScratchOff : wire ≠ R.scratch)
    (b : Bool) (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (cvqcPrivate12_unrotateSites R axes sites) (cvqcPrivate12_setTrack wire b ψ) =
      cvqcPrivate12_setTrack wire b (runLayered (cvqcPrivate12_unrotateSites R axes sites) ψ) := by
  induction sites generalizing ψ with
  | nil => rfl
  | cons i sites ih =>
    have hSet : ∀ x, x R.scratch = true → cvqcPrivate12_setTrack wire b ψ x = 0 := by
      intro x hx
      exact hScratch _ ((Function.update_of_ne hScratchOff.symm b x).trans hx)
    simp only [cvqcPrivate12_unrotateSites, cvqcPrivate12_run_append, siteRotation_inverse R i (axes i) _ hSet,
      siteRotation_inverse R i (axes i) ψ hScratch, cvqcPrivate12_siteMix_setTrack R i _ wire (hData i) hControl]
    exact ih _ (cvqcPrivate12_siteMix_zero_track R i _ _ (R.scratchOffData i) _ hScratch)

/-- Rotate, compute a single binary flag, and restore the requested basis.
In particular the rejected branch need not resolve any individual site. -/
def defectCircuit {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) : Layered m :=
  (cvqcPrivate12_rotateSites L.rotation axes (List.finRange 9) ++ NativeLiteralMatch.circuit L.matcher) ++
    cvqcPrivate12_unrotateSites L.rotation axes (List.finRange 9)

private noncomputable def cvqcPrivate12_keepMatching {m : ℕ} (L : NativeLiteralMatch.Layout m)
    (b : Bool) (ψ : QState m) : QState m :=
  fun x => if NativeLiteralMatch.patternMatches L x = b then ψ x else 0

/-- The rotated-basis projection onto either binary outcome, transported
back to the original quantum memory. -/
noncomputable def defectBranch {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (b : Bool) (ψ : QState m) : QState m :=
  let sites := List.finRange 9
  runLayered (cvqcPrivate12_unrotateSites L.rotation axes sites)
    (cvqcPrivate12_keepMatching L.matcher b (runLayered (cvqcPrivate12_rotateSites L.rotation axes sites) ψ))

private theorem cvqcPrivate12_pattern_setTrack {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m) (b : Bool) :
    NativeLiteralMatch.patternMatches L (Function.update x L.target b) =
      NativeLiteralMatch.patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht

private theorem cvqcPrivate12_flagSlice_afterMatch {m : ℕ} (L : NativeLiteralMatch.Layout m) (ψ : QState m)
    (hClean : ∀ x, NativeLiteralMatch.dirty L x → ψ x = 0)
    (hFlag : ∀ x, x L.target = true → ψ x = 0) (b : Bool) :
    cvqcPrivate12_setTrack L.target b (runLayered (NativeLiteralMatch.circuit L) ψ) =
      cvqcPrivate12_setTrack L.target false (cvqcPrivate12_keepMatching L b ψ) := by
  funext x
  simp only [cvqcPrivate12_setTrack, NativeLiteralMatch.run_circuit L ψ hClean, Function.update_self, cvqcPrivate12_pattern_setTrack,
    Function.update_idem, cvqcPrivate12_keepMatching]
  cases hm : NativeLiteralMatch.patternMatches L x <;> cases b
  all_goals simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  all_goals exact hFlag _ (Function.update_self _ _ _)

/-- On initialized scratch, reading the single new flag gives the full
binary projector branch and no finer measurement of its rejection space. -/
theorem defectCircuit_slice {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatchScratch : ∀ x, NativeLiteralMatch.dirty L.matcher x → ψ x = 0)
    (hFlag : ∀ x, x L.matcher.target = true → ψ x = 0) (b : Bool) (x : Qubits m) :
    runLayered (defectCircuit L axes) ψ (Function.update x L.matcher.target b) =
      defectBranch L axes b ψ (Function.update x L.matcher.target false) := by
  let is := List.finRange 9
  let rot := L.rotation
  let matchLayout := L.matcher
  let φ := runLayered (cvqcPrivate12_rotateSites rot axes is) ψ
  have hφMatch : ∀ x, NativeLiteralMatch.dirty matchLayout x → φ x = 0 := by
    intro y hy
    rcases hy with hz | ⟨j, hj⟩
    · exact cvqcPrivate12_rotateSites_zero_track rot axes is _ L.zeroOffData ψ hScratch (fun x h => hMatchScratch x (Or.inl h)) y hz
    · exact cvqcPrivate12_rotateSites_zero_track rot axes is _ (L.flagsOffData j) ψ hScratch
        (fun x h => hMatchScratch x (Or.inr ⟨j, h⟩)) y hj
  have hφFlag := cvqcPrivate12_rotateSites_zero_track rot axes is matchLayout.target L.flagOffData ψ hScratch hFlag
  have hφScratch := cvqcPrivate12_rotateSites_scratch_clean rot axes is ψ hScratch
  let φMatched := runLayered (NativeLiteralMatch.circuit matchLayout) φ
  have hφMatched : ∀ x, x rot.scratch = true → φMatched x = 0 := by
    intro y hy
    change runLayered (NativeLiteralMatch.circuit matchLayout) φ y = 0
    rw [NativeLiteralMatch.run_circuit matchLayout φ hφMatch]
    exact hφScratch _ ((Function.update_of_ne L.flagOffScratch.symm _ y).trans hy)
  have hψKeep : ∀ x, x rot.scratch = true → cvqcPrivate12_keepMatching matchLayout b φ x = 0 := by
    intro y hy
    have hz : φ y = 0 := hφScratch y hy
    simp only [cvqcPrivate12_keepMatching, hz, ite_self]
  have h := cvqcPrivate12_unrotateSites_setTrack rot axes is matchLayout.target L.flagOffData L.flagOffControl
    L.flagOffScratch b φMatched hφMatched
  have h' := cvqcPrivate12_unrotateSites_setTrack rot axes is matchLayout.target L.flagOffData L.flagOffControl
    L.flagOffScratch false (cvqcPrivate12_keepMatching matchLayout b φ) hψKeep
  have he : cvqcPrivate12_setTrack matchLayout.target b (runLayered (cvqcPrivate12_unrotateSites rot axes is) φMatched) =
      cvqcPrivate12_setTrack matchLayout.target false (runLayered (cvqcPrivate12_unrotateSites rot axes is) (cvqcPrivate12_keepMatching matchLayout b φ)) := by
    rw [← h, ← h', cvqcPrivate12_flagSlice_afterMatch matchLayout φ hφMatch hφFlag]
  simp only [defectCircuit, cvqcPrivate12_run_append, defectBranch]
  exact congrFun he x

private theorem cvqcPrivate12_siteMix_add {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ φ : QState m) :
    siteMix R i U (ψ + φ) = siteMix R i U ψ + siteMix R i U φ := by
  funext x
  simp only [siteMix, apply1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem cvqcPrivate12_unrotateSites_add {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ φ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) (hφ : ∀ x, x R.scratch = true → φ x = 0) :
    runLayered (cvqcPrivate12_unrotateSites R axes sites) (ψ + φ) =
      runLayered (cvqcPrivate12_unrotateSites R axes sites) ψ + runLayered (cvqcPrivate12_unrotateSites R axes sites) φ := by
  induction sites generalizing ψ φ with
  | nil => rfl
  | cons i sites ih =>
    have hBoth (x : Qubits m) (hx : x R.scratch = true) : (ψ + φ) x = 0 := by
      simp only [Pi.add_apply, hψ x hx, hφ x hx, add_zero]
    simp only [cvqcPrivate12_unrotateSites, cvqcPrivate12_run_append, siteRotation_inverse R i (axes i) _ hBoth,
      siteRotation_inverse R i (axes i) _ hψ, siteRotation_inverse R i (axes i) _ hφ, cvqcPrivate12_siteMix_add]
    exact ih _ _ (cvqcPrivate12_siteMix_zero_track R i _ _ (R.scratchOffData i) ψ hψ)
      (cvqcPrivate12_siteMix_zero_track R i _ _ (R.scratchOffData i) φ hφ)

/-- The two branch operators add to the identity. In particular the failure
branch is the coherent complementary projector. -/
theorem defectBranch_false_add_true {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0) :
    defectBranch L axes false ψ + defectBranch L axes true ψ = ψ := by
  let is := List.finRange 9
  let R := L.rotation
  let φ := runLayered (cvqcPrivate12_rotateSites R axes is) ψ
  have hφ : ∀ x, x R.scratch = true → φ x = 0 := cvqcPrivate12_rotateSites_scratch_clean R axes is ψ hScratch
  have hKeep (b : Bool) (x : Qubits m) (hx : x R.scratch = true) : cvqcPrivate12_keepMatching L.matcher b φ x = 0 := by
    simp only [cvqcPrivate12_keepMatching, hφ x hx, ite_self]
  have hSum : cvqcPrivate12_keepMatching L.matcher false φ + cvqcPrivate12_keepMatching L.matcher true φ = φ := by
    funext x
    cases b : NativeLiteralMatch.patternMatches L.matcher x <;> simp [cvqcPrivate12_keepMatching, b]
  change runLayered (cvqcPrivate12_unrotateSites R axes is) (cvqcPrivate12_keepMatching L.matcher false φ) +
    runLayered (cvqcPrivate12_unrotateSites R axes is) (cvqcPrivate12_keepMatching L.matcher true φ) = ψ
  rw [← cvqcPrivate12_unrotateSites_add R axes is _ _ (hKeep false) (hKeep true), hSum]
  exact cvqcPrivate12_unrotateSites_rotateSites R axes is ψ

private noncomputable def cvqcPrivate12_keepAssigned {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (sites : List (Fin 9)) (ψ : QState m) : QState m :=
  fun x => if sites.all (fun i => x (R.data i) == v i) then ψ x else 0

private theorem cvqcPrivate12_keepAssigned_clean {m : ℕ} (R : RotationLayout m) (v : Qubits 9) (sites : List (Fin 9))
    (ψ : QState m) (h : ∀ x, x R.scratch = true → ψ x = 0) :
    ∀ x, x R.scratch = true → cvqcPrivate12_keepAssigned R v sites ψ x = 0 := by
  intro x hx
  simp only [cvqcPrivate12_keepAssigned, h x hx, ite_self]

private theorem cvqcPrivate12_keepAssigned_cons {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (sites : List (Fin 9)) (ψ : QState m) :
    cvqcPrivate12_keepAssigned R v (i :: sites) ψ = cvqcPrivate12_keepAssigned R v [i] (cvqcPrivate12_keepAssigned R v sites ψ) := by
  funext x
  simp only [cvqcPrivate12_keepAssigned, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  by_cases h : (x (R.data i) == v i) = true <;> simp [h]

private theorem cvqcPrivate12_keepAssigned_siteMix {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (sites : List (Fin 9)) (hi : i ∉ sites) (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    cvqcPrivate12_keepAssigned R v sites (siteMix R i U ψ) = siteMix R i U (cvqcPrivate12_keepAssigned R v sites ψ) := by
  funext x
  have hRead (a : Bool) :
      (sites.all fun j => Function.update x (R.data i) a (R.data j) == v j) =
      (sites.all fun j => x (R.data j) == v j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h j hj
      have hNe : R.data j ≠ R.data i := fun he => hi (R.data.injective he ▸ hj)
      simpa only [Function.update_of_ne hNe] using h j hj
    · intro h j hj
      have hNe : R.data j ≠ R.data i := fun he => hi (R.data.injective he ▸ hj)
      simpa only [Function.update_of_ne hNe] using h j hj
  simp only [cvqcPrivate12_keepAssigned, siteMix, apply1, hRead]
  by_cases h : sites.all (fun j => x (R.data j) == v j) <;> simp [h]

private theorem cvqcPrivate12_siteMix_mul {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix R i U (siteMix R i V ψ) = siteMix R i (fun b => U b * V b) ψ := by
  funext x
  simp only [siteMix, apply1, Function.update_of_ne (R.controlOffData i), Function.update_self,
    Function.update_idem, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate12_siteMix_comm {m : ℕ} (R : RotationLayout m) (i j : Fin 9) (hij : i ≠ j)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix R i U (siteMix R j V ψ) = siteMix R j V (siteMix R i U ψ) := by
  funext x
  have h := fun he => hij (R.data.injective he)
  simp only [siteMix, apply1, Function.update_of_ne (R.controlOffData i), Function.update_of_ne (R.controlOffData j),
    Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.update_comm h]
  ring

private theorem cvqcPrivate12_unrotateSites_siteMix {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (i : Fin 9) (sites : List (Fin 9)) (hi : i ∉ sites) (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (cvqcPrivate12_unrotateSites R axes sites) (siteMix R i U ψ) =
      siteMix R i U (runLayered (cvqcPrivate12_unrotateSites R axes sites) ψ) := by
  induction sites generalizing ψ with
  | nil => rfl
  | cons j sites ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hRest : i ∉ sites := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have hSite := cvqcPrivate12_siteMix_zero_track R i U _ (R.scratchOffData i) ψ hψ
    simp only [cvqcPrivate12_unrotateSites, cvqcPrivate12_run_append, siteRotation_inverse R j (axes j) _ hSite,
      siteRotation_inverse R j (axes j) ψ hψ, cvqcPrivate12_siteMix_comm R j i hj.symm]
    exact ih hRest _ (cvqcPrivate12_siteMix_zero_track R j _ _ (R.scratchOffData j) ψ hψ)

private noncomputable def cvqcPrivate12_basisFilter (v : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b = v then 1 else 0

private theorem cvqcPrivate12_keepAssigned_single {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (ψ : QState m) :
    cvqcPrivate12_keepAssigned R v [i] ψ = siteMix R i (fun _ => cvqcPrivate12_basisFilter (v i)) ψ := by
  funext x
  rw [show siteMix R i (fun _ => cvqcPrivate12_basisFilter (v i)) ψ x =
      (∑ z : Bool, cvqcPrivate12_basisFilter (v i) (x (R.data i)) z * ψ (Function.update x (R.data i) z)) from rfl]
  rw [Finset.sum_eq_single (x (R.data i))]
  · simp only [cvqcPrivate12_keepAssigned, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq,
      cvqcPrivate12_basisFilter, Matrix.diagonal_apply_eq, Function.update_eq_self, ite_mul, zero_mul, one_mul]
  · intro z _ hz
    simp [cvqcPrivate12_basisFilter, Matrix.diagonal_apply_ne _ (Ne.symm hz)]
  · simp

private theorem cvqcPrivate12_basisFilter_conjugate (w : Axis) (u v : Bool) :
    (siteBasisMatrix w u)ᴴ * (cvqcPrivate12_basisFilter v * siteBasisMatrix w u) = siteEffect w u v := by
  rw [← siteBasisMatrix_dyad]
  ext a b
  cases v <;> cases a <;> cases b <;>
    simp [cvqcPrivate12_basisFilter, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private theorem cvqcPrivate12_unrotate_keepAssigned_rotate {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (sites : List (Fin 9)) (hs : sites.Nodup) (ψ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (cvqcPrivate12_unrotateSites R axes sites) (cvqcPrivate12_keepAssigned R v sites (runLayered (cvqcPrivate12_rotateSites R axes sites) ψ)) =
      applySiteEffects R axes v ψ sites := by
  induction sites with
  | nil =>
    change cvqcPrivate12_keepAssigned R v [] ψ = ψ
    funext x
    simp [cvqcPrivate12_keepAssigned]
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    let φ := runLayered (cvqcPrivate12_rotateSites R axes is) ψ
    have hφ : ∀ x, x R.scratch = true → φ x = 0 := cvqcPrivate12_rotateSites_scratch_clean R axes is ψ hψ
    let U := siteBasisMatrix (axes i)
    let χ := cvqcPrivate12_keepAssigned R v is φ
    have hχ : ∀ x, x R.scratch = true → χ x = 0 := cvqcPrivate12_keepAssigned_clean R v is φ hφ
    have hFiltered : cvqcPrivate12_keepAssigned R v (i :: is) (runLayered (siteRotation R i (axes i)) φ) =
        cvqcPrivate12_keepAssigned R v [i] (siteMix R i U χ) := by
      calc
        _ = cvqcPrivate12_keepAssigned R v (i :: is) (siteMix R i U φ) :=
          congrArg (cvqcPrivate12_keepAssigned R v (i :: is)) (siteRotation_eq_mix R i (axes i) φ hφ)
        _ = cvqcPrivate12_keepAssigned R v [i] (cvqcPrivate12_keepAssigned R v is (siteMix R i U φ)) := cvqcPrivate12_keepAssigned_cons R v i is _
        _ = _ := congrArg (cvqcPrivate12_keepAssigned R v [i]) (cvqcPrivate12_keepAssigned_siteMix R v i is hi U φ)
    rw [cvqcPrivate12_rotateSites, cvqcPrivate12_run_append, applySiteEffects, hFiltered, cvqcPrivate12_keepAssigned_single]
    have hClean : ∀ x, x R.scratch = true → siteMix R i (fun _ => cvqcPrivate12_basisFilter (v i)) (siteMix R i U χ) x = 0 :=
      cvqcPrivate12_siteMix_zero_track R i _ _ (R.scratchOffData i) _
        (cvqcPrivate12_siteMix_zero_track R i U _ (R.scratchOffData i) χ hχ)
    simp only [cvqcPrivate12_unrotateSites, cvqcPrivate12_run_append]
    rw [siteRotation_inverse R i (axes i) _ hClean, cvqcPrivate12_siteMix_mul R i (fun _ => cvqcPrivate12_basisFilter (v i)) U χ,
      cvqcPrivate12_siteMix_mul]
    have hOperator : (fun b => (siteBasisMatrix (axes i) b)ᴴ * (cvqcPrivate12_basisFilter (v i) * U b)) =
        (fun b => siteEffect (axes i) b (v i)) := funext fun b => cvqcPrivate12_basisFilter_conjugate (axes i) b (v i)
    rw [hOperator, cvqcPrivate12_unrotateSites_siteMix R axes i is hi _ χ hχ, ih hs]

/-- The matching branch implements the product of the nine
orientation-dependent site projectors in the source state definition. -/
theorem defectBranch_true_eq_siteEffects {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatch : ∀ x : Qubits m, NativeLiteralMatch.patternMatches L.matcher x =
      decide (x ∘ L.rotation.data = v)) :
    defectBranch L axes true ψ = applySiteEffects L.rotation axes v ψ (List.finRange 9) := by
  have hFilter (φ : QState m) :
      cvqcPrivate12_keepMatching L.matcher true φ = cvqcPrivate12_keepAssigned L.rotation v (List.finRange 9) φ := by
    funext x
    have h : ((List.finRange 9).all (fun i => x (L.rotation.data i) == v i)) = true ↔
        x ∘ L.rotation.data = v := by
      simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
      exact ⟨funext, fun h => congrFun h⟩
    simp only [cvqcPrivate12_keepMatching, cvqcPrivate12_keepAssigned, hMatch, decide_eq_true_eq, h]
  rw [defectBranch, hFilter]
  exact cvqcPrivate12_unrotate_keepAssigned_rotate L.rotation axes v _ (List.nodup_finRange 9) ψ hScratch

/-- The unsuccessful branch is the complementary source projector. -/
theorem defectBranch_false_eq_siteEffects {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatch : ∀ x : Qubits m, NativeLiteralMatch.patternMatches L.matcher x =
      decide (x ∘ L.rotation.data = v)) :
    defectBranch L axes false ψ = ψ - applySiteEffects L.rotation axes v ψ (List.finRange 9) := by
  rw [eq_sub_iff_add_eq, ← defectBranch_true_eq_siteEffects L axes v ψ hScratch hMatch]
  exact defectBranch_false_add_true L axes ψ hScratch

theorem applySiteEffects_zero_track {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (v : Qubits 9)
    (sites : List (Fin 9)) (wire : Fin m) (hWire : ∀ i, wire ≠ R.data i)
    (ψ : QState m) (hZero : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → applySiteEffects R axes v ψ sites x = 0 := by
  induction sites with
  | nil => exact hZero
  | cons i sites ih =>
    exact cvqcPrivate12_siteMix_zero_track R i _ wire (hWire i) _ ih

private theorem cvqcPrivate12_numInstr_append {m : ℕ} (a b : Layered m) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem cvqcPrivate12_siteRotation_numInstr_le {m : ℕ} (R : RotationLayout m) (i : Fin 9) (w : Axis) :
    numInstr (siteRotation R i w) ≤ 677 := by
  have hLen : ∀ j : Fin 9, ∀ a : Axis, (bobAxisWord j a).length + (aliceAxisWord j a).length ≤ 9 := by decide
  have hb := R.circuit_numInstr_le (bobAxisWord i w)
  have ha := R.circuit_numInstr_le (aliceAxisWord i w)
  have hw := hLen i w
  have hFlip : numInstr (bitFlipWord R.control) = 1 := rfl
  simp only [siteRotation, conditionalRotation, cvqcPrivate12_numInstr_append, hFlip]
  omega

private theorem cvqcPrivate12_rotateSites_numInstr_le {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    numInstr (cvqcPrivate12_rotateSites R axes sites) ≤ 677 * sites.length := by
  induction sites with
  | nil => simp [cvqcPrivate12_rotateSites, numInstr]
  | cons i sites ih =>
    simp only [cvqcPrivate12_rotateSites, cvqcPrivate12_numInstr_append, List.length_cons]
    have hi := cvqcPrivate12_siteRotation_numInstr_le R i (axes i)
    omega

private theorem cvqcPrivate12_unrotateSites_numInstr_le {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    numInstr (cvqcPrivate12_unrotateSites R axes sites) ≤ (7 * 677) * sites.length := by
  induction sites with
  | nil => simp [cvqcPrivate12_unrotateSites, numInstr]
  | cons i sites ih =>
    simp only [cvqcPrivate12_unrotateSites, cvqcPrivate12_numInstr_append, List.length_cons]
    have hi := (inverseNativeCircuit_numInstr_le (siteRotation R i (axes i))).trans
      (Nat.mul_le_mul_left 7 (cvqcPrivate12_siteRotation_numInstr_le R i (axes i)))
    omega

/-- Gate count of the single-flag circuit. The rotated register is always the
nine physical data sites, independently of the size of the retained memory. -/
theorem defectCircuit_numInstr_le {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) :
    numInstr (defectCircuit L axes) ≤ 48744 + (2 + 35 * (126 * (L.matcher.pattern.length + 1) + 92)) := by
  have hr := cvqcPrivate12_rotateSites_numInstr_le L.rotation axes (List.finRange 9)
  have hi := cvqcPrivate12_unrotateSites_numInstr_le L.rotation axes (List.finRange 9)
  have hm := NativeLiteralMatch.circuit_numInstr_le L.matcher
  simp only [List.length_finRange] at hr hi
  simp only [defectCircuit, cvqcPrivate12_numInstr_append]
  omega

private theorem cvqcPrivate12_rotateSites_valid {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    ∀ l ∈ cvqcPrivate12_rotateSites R axes sites, LayerOk l := by
  induction sites with
  | nil => simp [cvqcPrivate12_rotateSites]
  | cons i sites ih =>
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact ih _ h
    · exact siteRotation_valid R i (axes i) _ h

private theorem cvqcPrivate12_unrotateSites_valid {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    ∀ l ∈ cvqcPrivate12_unrotateSites R axes sites, LayerOk l := by
  induction sites with
  | nil => simp [cvqcPrivate12_unrotateSites]
  | cons i sites ih =>
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact inverseNativeCircuit_layerOk _ _ h
    · exact ih _ h

theorem defectCircuit_valid {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) :
    ∀ l ∈ defectCircuit L axes, LayerOk l := by
  intro l hl
  simp only [defectCircuit, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact cvqcPrivate12_rotateSites_valid L.rotation axes _ _ hl
  · exact NativeLiteralMatch.circuit_valid L.matcher _ hl
  · exact cvqcPrivate12_unrotateSites_valid L.rotation axes _ _ hl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlProjection


set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem cvqcPrivate13_controlProjection_leftEigen {A : Type*} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℂ) (hT : T * T = 1) (b : Bool) :
    T * controlProjection T b = answerSign b • controlProjection T b := by
  cases b <;> simp [controlProjection, answerSign, Matrix.mul_add, hT] <;> module

private theorem cvqcPrivate13_product_leftEigen {A J : Type*} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℂ) (P : J → Matrix A A ℂ) (u : J) (z : ℂ)
    (hComm : ∀ j : J, Commute T (P j)) (hEigen : T * P u = z • P u)
    (l : List J) (hMem : u ∈ l) :
    T * projectorProduct P l = z • projectorProduct P l := by
  induction l with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons j l ih =>
    simp only [projectorProduct]
    rcases List.mem_cons.mp hMem with rfl | hu
    · rw [← Matrix.mul_assoc, hEigen, Matrix.smul_mul]
    · rw [← Matrix.mul_assoc, (hComm j).eq, Matrix.mul_assoc, ih hu, Matrix.mul_smul]

/-- For a request fixed to the indicated Pauli, every good decoded branch
is an eigenstate of its exact signed source operator. -/
theorem sourceTwirl_goodProjector_eigen {A : Type*} [Fintype A] [DecidableEq A]
    (i : Fin 19) (axes : Fin 9 → Axis) (lab : Str)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    minusSectorAction (sourceTwirlTagElement i) * canonicalPreparationProjector A axes lab =
      answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab) •
        canonicalPreparationProjector A axes lab := by
  let j := (sourceTwirlCoordinate i).2
  let U : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ := canonicalMixedParity axes (coordinateMask j)
  let P := preparationCoordinateEffect A axes lab
  have hWord : U = minusSectorAction (sourceTwirlTagElement i) := by
    unfold U
    rw [canonicalMixedParity_coordinate, hAxis, canonicalAxisParity_pauli _ _ (sourceTwirlAxis_isPauli i),
      sourceTwirlTagElement_eq_axis]
  rw [← hWord]
  unfold canonicalPreparationProjector
  apply cvqcPrivate13_product_leftEigen U P j _
  · intro k
    have h := canonicalMixedParity_coordinates_commute (A := A) axes j k
    have hU : U * canonicalMixedParity axes (coordinateMask k) =
        canonicalMixedParity axes (coordinateMask k) * U := h.eq
    change U * P k = P k * U
    simp only [P, preparationCoordinateEffect, controlProjection, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hU]
  · have h := canonicalMixedParity_coordinate_involution (A := A) axes j
    exact cvqcPrivate13_controlProjection_leftEigen U h.2 _
  · exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- The diagonal good dyad is fixed by the actual native word, including the
phase-corrected Y at the last coordinate of the source expansion. -/
theorem nativeTwirlGood_dyad_fixed {n : ℕ} (i : Fin 19) (axes : Fin 9 → Axis) (lab : Str)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    let v := retainedSignedDataChart n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ)
    nativeTwirlGenerator n i.val (Matrix.vecMulVec v (star v)) = Matrix.vecMulVec v (star v) := by
  let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
  let v := retainedSignedDataChart n u
  have hGen : nativeTwirlGenerator n i.val = nativeWordChannel (nativeSourceTwirlWord n i) := by
    change nativeWordChannel (if h : i.val < 19 then nativeSourceTwirlWord n ⟨i.val, h⟩ else []) = _
    rw [dif_pos i.isLt]
  have hAct := (retainedSignedDataChart_twirlWord i u).symm
  have hP := sourceTwirl_goodProjector_eigen (A := Qubits n) i axes lab hAxis
  have hV : runLayered (nativeSourceTwirlWord n i) v =
      answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab) • v := by
    refine hAct.trans ?_
    rw [show (minusSectorAction (sourceTwirlTagElement i)) *ᵥ u =
        (minusSectorAction (sourceTwirlTagElement i) * canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ
      from Matrix.mulVec_mulVec _ _ _, hP, Matrix.smul_mulVec, map_smul]
  change nativeTwirlGenerator n i.val (Matrix.vecMulVec v (star v)) = Matrix.vecMulVec v (star v)
  rw [hGen, nativeWordChannel_dyad, hV]
  cases preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab
  · simp [answerSign]
  · ext x y
    simp [answerSign, Matrix.vecMulVec_apply]

/-- The good output of the actual preparation request, with the old report
and its decoded label summed out after the exact branch projector. -/
noncomputable def physicalRetainedGoodDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    let lab := decodedLabel S κ L ℓ r q decode
    let v := retainedSignedDataChart n
      (canonicalPreparationProjector (Qubits n) axes lab *ᵥ (sourceSignedDilation B anchor *ᵥ φ r))
    Matrix.vecMulVec v (star v)

/-- The Section 12 projected-branch invariance, evaluated on the literal
native output for any fixed request prescribed at the relevant site. -/
theorem physicalRetainedGoodDensity_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (i : Fin 19)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    sourceTwirlTerm (nativeTwirlGenerator n) i.val
      (physicalRetainedGoodDensity S κ L first B prep anchor axes decode) = 0 := by
  let Γ := physicalRetainedGoodDensity S κ L first B prep anchor axes decode
  have hFixed : nativeTwirlGenerator n i.val Γ = Γ := by
    simp only [Γ, physicalRetainedGoodDensity, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact nativeTwirlGood_dyad_fixed i axes _ hAxis _
  change sourceTwirlTerm (nativeTwirlGenerator n) i.val Γ = _
  simp only [sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    hFixed, sub_self, smul_zero]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlDistribution


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

abbrev SourceAxisRequest := Fin 9 → Axis

/-- The auxiliary request keeps all other axes and fixes the indicated
site to X, Z or the flag-sensitive Y. -/
def forcedSourceAxes (i : Fin 19) (axes : SourceAxisRequest) : SourceAxisRequest :=
  Function.update axes (sourceTwirlCoordinate i).2 (sourceTwirlCoordinate i).1

def forcedSourceQuestion (i : Fin 19) (axes : SourceAxisRequest) : Question 9 :=
  preparationQuestion 9 (forcedSourceAxes i axes)

noncomputable def sourceAxisMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : SourceAxisRequest → E) : E :=
  (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ a, f a

private theorem cvqcPrivate14_sourceAxisWeight_nonneg : 0 ≤ (Fintype.card SourceAxisRequest : ℝ)⁻¹ := by positivity

private theorem cvqcPrivate14_sourceAxisWeight_total :
    (Fintype.card SourceAxisRequest : ℝ)⁻¹ * (Fintype.card SourceAxisRequest : ℝ) = 1 := by
  have h : (Fintype.card SourceAxisRequest : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := SourceAxisRequest))
  exact inv_mul_cancel₀ h

private theorem cvqcPrivate14_sourceAxisMean_constant_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) (f : SourceAxisRequest → E) : sourceAxisMean (fun a => x - f a) = x - sourceAxisMean f := by
  simp only [sourceAxisMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
  have h : (Fintype.card SourceAxisRequest : ℝ)⁻¹ • (Fintype.card SourceAxisRequest • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, cvqcPrivate14_sourceAxisWeight_total, one_smul]
  rw [h]

private theorem cvqcPrivate14_sourceAxisMean_abs_le (f : SourceAxisRequest → ℝ) (η : ℝ) (h : ∀ a, |f a| ≤ η) :
    |sourceAxisMean f| ≤ η := by
  let w := (Fintype.card SourceAxisRequest : ℝ)⁻¹
  change |w * ∑ a, f a| ≤ η
  rw [abs_mul, abs_of_nonneg cvqcPrivate14_sourceAxisWeight_nonneg]
  calc
    _ ≤ w * ∑ a, |f a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) cvqcPrivate14_sourceAxisWeight_nonneg
    _ ≤ w * ∑ _a : SourceAxisRequest, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) cvqcPrivate14_sourceAxisWeight_nonneg
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, cvqcPrivate14_sourceAxisWeight_total, one_mul]

/-- The actual average auxiliary density for the source's alternative
questions. The overwritten coordinate has no effect on the other choices. -/
noncomputable def physicalRetainedForcedDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  sourceAxisMean (fun axes =>
    physicalRetainedSourceDensity S κ L first B prep anchor (forcedSourceQuestion i axes))

noncomputable def physicalRetainedForcedGoodDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  sourceAxisMean (fun axes =>
    physicalRetainedGoodDensity S κ L first B prep anchor (forcedSourceAxes i axes) decode)

theorem physicalRetainedForcedGoodDensity_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19) (decode : RSPFirstDecoder) :
    sourceTwirlTerm (nativeTwirlGenerator n) i.val
      (physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode) = 0 := by
  simp only [physicalRetainedForcedGoodDensity, sourceAxisMean, map_smul, map_sum]
  have hx (axes : SourceAxisRequest) :
      sourceTwirlTerm (nativeTwirlGenerator n) i.val
        (physicalRetainedGoodDensity S κ L first B prep anchor (forcedSourceAxes i axes) decode) = 0 :=
    physicalRetainedGoodDensity_twirlTerm_zero S κ L first B prep anchor _ decode i
      (Function.update_self _ _ _)
  simp only [hx, Finset.sum_const_zero, smul_zero]

/-- The 20 η residual estimate with the uniformly varying auxiliary
questions from the source proof. -/
theorem nativeTwirlForcedResidual_le {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (requested reference : Question 9) (hRequested : requested.jointSize ≤ 3) (hReference : reference.jointSize ≤ 3)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSizeReq : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: requested.fixedCode (Question.frameWidth 9) ++ reference.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSizeAlt : ∀ (i : Fin 19) (axes : SourceAxisRequest) (b : Bool) (bits : Qubits i.val),
      (((nativeRetainedSourcePacket first B prep anchor (nativeTwirlOuterWord n i b bits ++ c) answer).cpaProver K N
        (true :: reference.fixedCode (Question.frameWidth 9) ++
         (forcedSourceQuestion i axes).fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
    |nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
      ∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val
        (sourceDensity reference - physicalRetainedForcedDensity S κ L first B prep anchor i))| ≤ 20 * η := by
  let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
  let test := nativeWordReadout c answer
  let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
  apply source_hiding_residual_bound test T (sourceDensity requested) (sourceDensity reference) _ η
  · exact nativeRetainedSource_hiding S κ L K N first B prep anchor requested reference
      hRequested hReference c answer σ η hCap hSizeReq hSecure
  · intro i
    change |test (T i (sourceDensity reference -
      sourceAxisMean (fun axes => sourceDensity (forcedSourceQuestion i axes))))| ≤ _
    rw [← cvqcPrivate14_sourceAxisMean_constant_sub]
    simp only [sourceAxisMean, map_smul, map_sum]
    apply cvqcPrivate14_sourceAxisMean_abs_le
    intro axes
    apply nativeTwirlReadoutGap_le
    intro b bits
    exact nativeRetainedSource_hiding S κ L K N first B prep anchor reference (forcedSourceQuestion i axes)
      hReference (by change 0 ≤ 3; decide) (nativeTwirlOuterWord n i b bits ++ c) answer σ η
      hCap (hSizeAlt i axes b bits) hSecure

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlFinish


set_option autoImplicit false
set_option maxRecDepth 8500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

private theorem cvqcPrivate15_nativeWordChannel_globalPhase {m : ℕ} (a b : Layered m) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ v : QState m, runLayered a v = z • runLayered b v) :
    nativeWordChannel a = nativeWordChannel b := by
  let U := (nativeCircuitLinear a).toMatrix'
  let V := (nativeCircuitLinear b).toMatrix'
  have hW : U = z • V := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.smul_mulVec, show U *ᵥ v = runLayered a v from wordOperator_mulVec a v,
      show V *ᵥ v = runLayered b v from wordOperator_mulVec b v, h v]
  have hOne : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  apply LinearMap.ext
  intro ρ
  change U * ρ * Uᴴ = V * ρ * Vᴴ
  rw [hW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (star z), hOne, one_smul]

private theorem cvqcPrivate15_flipAt_twice {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i (flipAt i x) = x := by
  simp only [flipAt, Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]

private theorem cvqcPrivate15_flipAt_commutes {m : ℕ} (i j : Fin m) (x : Qubits m) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [flipAt, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm (Ne.symm h) _ _ _

private theorem cvqcPrivate15_bitFlip_sq {m : ℕ} (i : Fin m) (v : QState m) :
    bitFlip i (bitFlip i v) = v := by
  funext x
  exact congrArg v (cvqcPrivate15_flipAt_twice i x)

private theorem cvqcPrivate15_bitPhase_sq {m : ℕ} (i : Fin m) (v : QState m) :
    bitPhase i (bitPhase i v) = v := by
  funext x
  cases hx : x i <;> simp [bitPhase, answerSign, hx]

private theorem cvqcPrivate15_bitPhase_flip {m : ℕ} (i j : Fin m) (v : QState m) :
    bitPhase i (bitFlip j v) =
      answerSign (decide (i = j)) • bitFlip j (bitPhase i v) := by
  funext x
  by_cases h : i = j
  · subst j
    simp only [bitPhase, bitFlip, flipAt_apply_eq, decide_true, Pi.smul_apply, smul_eq_mul]
    cases x i <;> simp [answerSign]
  · simp only [bitPhase, bitFlip, show decide (i = j) = false from decide_eq_false h, Pi.smul_apply, smul_eq_mul, flipAt_apply_ne h,
      show answerSign false = 1 from rfl, one_mul]

private def cvqcPrivate15_wirePauliWord {m : ℕ} (i : Fin m) (phase : Bool) : Layered m :=
  if phase then bitPhaseWord i else bitFlipWord i

private noncomputable def cvqcPrivate15_wirePauliAd {m : ℕ} (i : Fin m) (phase : Bool) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ :=
  nativeWordChannel (cvqcPrivate15_wirePauliWord i phase)

private theorem cvqcPrivate15_wirePauliAd_square {m : ℕ} (i : Fin m) (phase : Bool) :
    (cvqcPrivate15_wirePauliAd i phase).comp (cvqcPrivate15_wirePauliAd i phase) = LinearMap.id := by
  change (nativeWordChannel _).comp (nativeWordChannel _) = _
  rw [← nativeWordChannel_append, ← nativeWordChannel_nil m]
  apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ 1 (by simp)
  intro v
  cases phase
  · have h : runLayered (bitFlipWord i ++ bitFlipWord i) v =
        runLayered (bitFlipWord i) (runLayered (bitFlipWord i) v) := List.foldl_append
    change runLayered (bitFlipWord i ++ bitFlipWord i) v = 1 • v
    rw [h, run_bitFlipWord, run_bitFlipWord, cvqcPrivate15_bitFlip_sq, one_smul]
  · have h : runLayered (bitPhaseWord i ++ bitPhaseWord i) v =
        runLayered (bitPhaseWord i) (runLayered (bitPhaseWord i) v) := List.foldl_append
    change runLayered (bitPhaseWord i ++ bitPhaseWord i) v = 1 • v
    rw [h, run_bitPhaseWord, run_bitPhaseWord, cvqcPrivate15_bitPhase_sq, one_smul]

private theorem cvqcPrivate15_wirePauliAd_commute {m : ℕ} (i j : Fin m) (a b : Bool) :
    (cvqcPrivate15_wirePauliAd i a).comp (cvqcPrivate15_wirePauliAd j b) = (cvqcPrivate15_wirePauliAd j b).comp (cvqcPrivate15_wirePauliAd i a) := by
  change (nativeWordChannel _).comp (nativeWordChannel _) = (nativeWordChannel _).comp (nativeWordChannel _)
  rw [← nativeWordChannel_append, ← nativeWordChannel_append]
  have hRun (c d : Layered m) (v : QState m) : runLayered (c ++ d) v = runLayered d (runLayered c v) :=
    List.foldl_append
  cases a <;> cases b
  · apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ 1 (by simp)
    intro v
    simp only [cvqcPrivate15_wirePauliWord, Bool.false_eq_true, if_false, hRun, run_bitFlipWord, one_smul]
    funext x
    exact congrArg v (cvqcPrivate15_flipAt_commutes _ _ _)
  · symm
    apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ (answerSign (decide (j = i)))
    · cases (decide (j = i)) <;> simp [answerSign]
    · intro v
      simp only [cvqcPrivate15_wirePauliWord, Bool.false_eq_true, if_false, if_true, hRun, run_bitFlipWord, run_bitPhaseWord]
      exact cvqcPrivate15_bitPhase_flip j i v
  · apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ (answerSign (decide (i = j)))
    · cases (decide (i = j)) <;> simp [answerSign]
    · intro v
      simp only [cvqcPrivate15_wirePauliWord, Bool.false_eq_true, if_false, if_true, hRun, run_bitFlipWord, run_bitPhaseWord]
      exact cvqcPrivate15_bitPhase_flip i j v
  · apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ 1 (by simp)
    intro v
    simp only [cvqcPrivate15_wirePauliWord, if_true, hRun, run_bitPhaseWord, one_smul]
    funext x
    simp only [bitPhase]
    ring

private theorem cvqcPrivate15_nativeGenerator_site {n k : ℕ} (hk : k < 18) :
    nativeTwirlGenerator n k =
      cvqcPrivate15_wirePauliAd (retainedDataWire n ⟨k / 2, by omega⟩) (decide (k % 2 ≠ 0)) := by
  have h19 : k < 19 := by omega
  change nativeWordChannel (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) = _
  rw [dif_pos h19]
  unfold nativeSourceTwirlWord cvqcPrivate15_wirePauliAd cvqcPrivate15_wirePauliWord
  simp only [hk, dif_pos]
  by_cases he : k % 2 = 0 <;> simp [he]

private theorem cvqcPrivate15_correctedY_globalPhase {n : ℕ} (v : QState (regularTagWidth n)) :
    runLayered (nativeCorrectedY n 0) v =
      Complex.I • runLayered
        (bitPhaseWord (retainedDataWire n 0) ++ bitFlipWord (retainedDataWire n 0) ++ bitPhaseWord (retainedFlagWire n)) v := by
  let i := retainedDataWire n 0
  let j := retainedFlagWire n
  have hLocal : runLayered ([[.s i], [.s i], [.s i], [.x i], [.s i]] : Layered (regularTagWidth n)) v =
      Complex.I • bitFlip i (bitPhase i v) := by
    funext x
    have hX (w : QState (regularTagWidth n)) (y : Qubits (regularTagWidth n)) :
        (Instr.x i).apply w y = w (flipAt i y) := congrFun (run_bitFlipWord i w) y
    change (Instr.s i).apply ((Instr.x i).apply
      ((Instr.s i).apply ((Instr.s i).apply ((Instr.s i).apply v)))) x = _
    simp only [nativePhaseGate_run, hX, bitFlip, bitPhase, Pi.smul_apply, smul_eq_mul, flipAt_apply_eq]
    cases x i <;> simp [answerSign]
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], neg_mul]
  have hRun (c d : Layered (regularTagWidth n)) (u : QState (regularTagWidth n)) :
      runLayered (c ++ d) u = runLayered d (runLayered c u) := List.foldl_append
  change runLayered ([[.s i], [.s i], [.s i], [.x i], [.s i]] ++ bitPhaseWord j) v =
    Complex.I • runLayered (bitPhaseWord i ++ bitFlipWord i ++ bitPhaseWord j) v
  rw [hRun, hLocal, Steane.runLayered_smul]
  simp only [hRun, run_bitFlipWord, run_bitPhaseWord]

private theorem cvqcPrivate15_nativeGenerator_Y (n : ℕ) :
    nativeTwirlGenerator n 18 =
      (cvqcPrivate15_wirePauliAd (retainedFlagWire n) true).comp
        ((nativeTwirlGenerator n 0).comp (nativeTwirlGenerator n 1)) := by
  have h0 := cvqcPrivate15_nativeGenerator_site (n := n) (k := 0) (by decide)
  have h1 := cvqcPrivate15_nativeGenerator_site (n := n) (k := 1) (by decide)
  rw [h0, h1]
  change nativeWordChannel (nativeCorrectedY n 0) =
    (nativeWordChannel (bitPhaseWord (retainedFlagWire n))).comp
      ((nativeWordChannel (bitFlipWord (retainedDataWire n 0))).comp (nativeWordChannel (bitPhaseWord (retainedDataWire n 0))))
  rw [← nativeWordChannel_append, ← nativeWordChannel_append]
  apply cvqcPrivate15_nativeWordChannel_globalPhase _ _ Complex.I (by simp)
  exact cvqcPrivate15_correctedY_globalPhase

private theorem cvqcPrivate15_prefix_commutes_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ℕ → E →ₗ[ℝ] E) (R : E →ₗ[ℝ] E) (k : ℕ)
    (h : ∀ j < k, (A j).comp R = R.comp (A j)) (x : E) :
    sourceTwirlPrefix A k (R x) = R (sourceTwirlPrefix A k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hAt := LinearMap.congr_fun (h k (Nat.lt_succ_self _)) x
    simp only [LinearMap.comp_apply] at hAt
    have ht (j : ℕ) (hj : j < k) := h j (hj.trans (Nat.lt_succ_self _))
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, hAt, ← map_add, ← map_smul]
    exact ih ht _

private theorem cvqcPrivate15_prefix_absorbs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ℕ → E →ₗ[ℝ] E) (i k : ℕ) (hi : i < k)
    (hSquare : (A i).comp (A i) = LinearMap.id)
    (h : ∀ j < k, (A j).comp (A i) = (A i).comp (A j)) (x : E) :
    sourceTwirlPrefix A k (A i x) = sourceTwirlPrefix A k x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases hki : k = i
    · subst k
      have hh := LinearMap.congr_fun hSquare x
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hh
      simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, hh, add_comm]
    · have hAt := LinearMap.congr_fun (h k (Nat.lt_succ_self _)) x
      simp only [LinearMap.comp_apply] at hAt
      have ht (j : ℕ) (hj : j < k) := h j (hj.trans (Nat.lt_succ_self _))
      simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.id_apply, hAt, ← map_add, ← map_smul]
      exact ih (by omega) ht _

private theorem cvqcPrivate15_nativeTwirlGenerators_commute (n i j : ℕ) (hi : i < 18) (hj : j < 18) :
    (nativeTwirlGenerator n i).comp (nativeTwirlGenerator n j) =
      (nativeTwirlGenerator n j).comp (nativeTwirlGenerator n i) := by
  rw [cvqcPrivate15_nativeGenerator_site hi, cvqcPrivate15_nativeGenerator_site hj]
  exact cvqcPrivate15_wirePauliAd_commute _ _ _ _

/-- Full data twirling absorbs the Y data action, leaving only conjugation
by the physically retained flag wire. -/
theorem nativeFullTwirl_correctedY (n : ℕ) :
    (sourceTwirlPrefix (nativeTwirlGenerator n) 18).comp (nativeTwirlGenerator n 18) =
      (nativeWordChannel (bitPhaseWord (retainedFlagWire n))).comp
        (sourceTwirlPrefix (nativeTwirlGenerator n) 18) := by
  let D := sourceTwirlPrefix (nativeTwirlGenerator n) 18
  let A := nativeTwirlGenerator n
  let F := cvqcPrivate15_wirePauliAd (retainedFlagWire n) true
  have hF (k : ℕ) (hk : k < 18) : (A k).comp F = F.comp (A k) := by
    unfold A
    rw [cvqcPrivate15_nativeGenerator_site hk]
    exact cvqcPrivate15_wirePauliAd_commute _ _ _ _
  have hAbs (i : ℕ) (hi : i < 18) (x : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      D (A i x) = D x := by
    apply cvqcPrivate15_prefix_absorbs A i 18 hi
    · unfold A
      rw [cvqcPrivate15_nativeGenerator_site hi]
      exact cvqcPrivate15_wirePauliAd_square _ _
    · exact fun j hj => cvqcPrivate15_nativeTwirlGenerators_commute n j i hj hi
  apply LinearMap.ext
  intro ρ
  have hY := LinearMap.congr_fun (cvqcPrivate15_nativeGenerator_Y n) ρ
  simp only [LinearMap.comp_apply] at hY
  change D (A 18 ρ) = F (D ρ)
  rw [hY, cvqcPrivate15_prefix_commutes_right A F 18 hF, hAbs 0 (by decide), hAbs 1 (by decide)]

/-- The eighteen physical data averages followed by physical flag
dephasing give the exact nineteen-term telescoping identity. -/
theorem nativeSourceTwirl_telescopes {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ρ - ((1 / 2 : ℝ) • (LinearMap.id + nativeWordChannel (bitPhaseWord (retainedFlagWire n))) :
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ]
        Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
      (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ) =
        ∑ j : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) j.val ρ := by
  have h := sourceTwirl_difference (nativeTwirlGenerator n) 18 (nativeTwirlGenerator n 18)
    (nativeWordChannel (bitPhaseWord (retainedFlagWire n))) (nativeFullTwirl_correctedY n) ρ
  rw [Fin.sum_univ_eq_sum_range (fun j => sourceTwirlTerm (nativeTwirlGenerator n) j ρ) 19, Finset.sum_range_succ]
  rw [h, sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

end QSampVerif.HNTest

end


