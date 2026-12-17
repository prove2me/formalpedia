-- Prove2me | Definitions.hex_90.hex_4d.Def_CVQC_Compiler_51be4d0eb5
-- name    : CVQC_Compiler_51be4d0eb5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:42:20.850023+00:00
-- url     : https://prove2.me/theorems/904d795d-5363-54b3-b73a-1287009d70bf
-- title:
--   Framed List Runtime
-- statement:
--   - **Framed List Runtime.** Drop the first framed field while keeping the remaining fields in order. The input also supplies the number of fields to retain.
--   - **Eval Compiler Measure.** The classical preparation of the interpreter workspace carries each data-dependent amplitude factor on the same original data coordinate.
--   - **Adaptive Schedule Compiler.** All work cells reserved for future callbacks and report copies are clean.
--
--   The corresponding formal source files are [Lem_QSampVerif_FramedListRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FramedListRuntime.lean), [Lem_QSampVerif_NativeEvalCompilerMeasure](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalCompilerMeasure.lean), [Lem_QSampVerif_NativeAdaptiveScheduleCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveScheduleCompiler.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FramedListRuntime.lean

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

import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_4d.hex_b9.Def_CVQC_StatePreparation_c577613c51
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FramedListRuntime


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- Unary length of a list of self-delimiting fields. -/
theorem framedListLength_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (fields : List Str), f (tup fields) = unary fields.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨map,hMap,?_⟩
  intro fields
  rw [hm]
  have h1 (s : Str) : one s = [true] := by simp [one,StringTransducers.rewriteBits]
  induction fields with
  | nil => rfl
  | cons s tail ih =>
    rw [List.flatMap_cons,h1,ih]
    rfl

/-- Drop the first framed field while keeping the remaining fields in
order. The input also supplies the number of fields to retain. -/
theorem framedListTail_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (head : Str) (tail : List Str),
      f (tup [tup (head::tail),unary tail.length]) = tup tail := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let row (w : Str) := selfDelim (lookup (tup [inc (field 1 w),field 0 w]))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hInc.comp (hField 1)).tup2 (hField 0)))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro head tail
  let table := tup (head::tail)
  have hAt (j : ℕ) (hj : j < tail.length) : row (tup [table,unary j]) = selfDelim tail[j] := by
    let w := tup [table,unary j]
    change selfDelim (lookup (tup [inc (field 1 w),field 0 w])) = _
    rw [show field 1 w = unary j from hF 1 ![table,unary j],show field 0 w = table from hF 0 ![table,unary j]]
    have hIncEq : inc (unary j) = unary (j+1) := by
      simp [inc,StringTransducers.rewriteBits,unary,List.replicate_succ]
    rw [hIncEq,show table = tup (head::tail) from rfl,hl _ _ (by simpa using hj),List.getElem_cons_succ]
  change f (tup [table,unary tail.length]) = _
  rw [hs]
  have hTail : ((List.range tail.length).map fun j => row (tup [table,unary j])) = tail.map selfDelim := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hAt j (by simpa using h1)
  change ((List.range tail.length).map fun j => row (tup [table,unary j])).flatten = _
  rw [hTail]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalCompilerMeasure


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding BoundedStackExecution
open scoped Classical

noncomputable section

variable {m n gates reports cap localWidth : ℕ} {L : Layout m n gates reports}

private theorem cvqcPrivate2_data_before (loader : Loader m n gates reports) (x : Qubits m) :
    loader.before x ∘ dataWire loader.eval = x ∘ dataWire loader.eval := by
  let e := dataWire loader.eval
  have hSelf : Steane.replaceBits e x (x ∘ e) = x := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ _
    · exact Steane.replaceBits_outside _ _ _ _ h
  have h := HonestSourceEval.Loader.before_data loader (le_refl n) x (x ∘ e)
  change loader.before (Steane.replaceBits e x (x ∘ e)) = Steane.replaceBits e (loader.before x) (x ∘ e) at h
  rw [hSelf] at h
  funext i
  exact (congrFun h (e i)).trans (Steane.replaceBits_inside _ _ _ _)

private theorem cvqcPrivate2_compiler_data_disjoint (W : CompilerWires L localWidth cap) (i : Fin localWidth) (j : Fin n) :
    W.localBank i ≠ dataWire L j := W.offGate i _

private theorem cvqcPrivate2_replace_data_compiler (W : CompilerWires L localWidth cap) (x : Qubits m) (v : Qubits n) :
    Steane.replaceBits (dataWire L) x v ∘ W.localBank = x ∘ W.localBank := by
  funext i
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => cvqcPrivate2_compiler_data_disjoint W i j h.symm)

private theorem cvqcPrivate2_replace_compiler_data (W : CompilerWires L localWidth cap) (x : Qubits m) (v : Qubits localWidth) :
    Steane.replaceBits W.localBank x v ∘ dataWire L = x ∘ dataWire L := by
  funext i
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => cvqcPrivate2_compiler_data_disjoint W j i h)

/-- The classical preparation of the interpreter workspace carries each
data-dependent amplitude factor on the same original data coordinate. -/
theorem CompilerWires.preparation_data_mul (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) (f : QState n) (x : Qubits m) :
    runLayered (W.preparation hCap p) (fun y => f (y ∘ dataWire L) * ψ y) x =
      f (x ∘ dataWire L) * runLayered (W.preparation hCap p) ψ x := by
  let z := (W.loader hCap).before x
  let y := Steane.replaceBits W.localBank z a
  have hData : y ∘ dataWire L = x ∘ dataWire L :=
    (cvqcPrivate2_replace_compiler_data W z a).trans (cvqcPrivate2_data_before (W.loader hCap) x)
  have h := W.preparation_run hCap p a b hp (fun y => f (y ∘ dataWire L) * ψ y)
    (fun y hy => by rw [hψ y hy,mul_zero]) x
  change _ = (if z ∘ W.localBank = b then f (y ∘ dataWire L) * ψ y else 0) at h
  rw [h,W.preparation_run hCap p a b hp ψ hψ,hData]
  change (if z ∘ W.localBank = b then f (x ∘ dataWire L) * ψ y else 0) =
    f (x ∘ dataWire L) * (if z ∘ W.localBank = b then ψ y else 0)
  split <;> simp

theorem CompilerWires.embedded_preserves_local_basis (W : CompilerWires L localWidth cap) (c : Layered n)
    (a : Qubits localWidth) (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    ∀ x, x ∘ W.localBank ≠ a → runLayered (Steane.embedCircuit (dataWire L) c) ψ x = 0 := by
  intro x hx
  rw [Steane.runEmbedded_apply]
  have hZero : (fun v => ψ (Steane.replaceBits (dataWire L) x v)) = 0 := by
    funext v
    exact hψ _ (fun he => hx ((cvqcPrivate2_replace_data_compiler W x v).symm.trans he))
  rw [hZero]
  exact congrFun (Steane.runLayered_zero c) _

/-- The classical compiler and installation stages commute with every circuit
on the fixed interpreter's shared data bank, on a fixed classical input. -/
theorem CompilerWires.preparation_commutes_data (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    runLayered (Steane.embedCircuit (dataWire L) c) (runLayered (W.preparation hCap p) ψ) =
      runLayered (W.preparation hCap p) (runLayered (Steane.embedCircuit (dataWire L) c) ψ) := by
  let e := dataWire L
  let loader := W.loader hCap
  let η := runLayered (Steane.embedCircuit e c) ψ
  let ζ := runLayered (W.preparation hCap p) ψ
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  funext x
  let z := loader.before x
  let y := Steane.replaceBits W.localBank z a
  have hBasis : runLayered (W.preparation hCap p) η x = if z ∘ W.localBank = b then η y else 0 :=
    W.preparation_run hCap p a b hp η hη x
  have hData : y ∘ e = x ∘ e := (cvqcPrivate2_replace_compiler_data W z a).trans (cvqcPrivate2_data_before loader x)
  have hPull (v : Qubits n) : ζ (Steane.replaceBits e x v) =
      if z ∘ W.localBank = b then ψ (Steane.replaceBits e y v) else 0 := by
    have he : loader.before (Steane.replaceBits e x v) = Steane.replaceBits e z v :=
      HonestSourceEval.Loader.before_data loader (le_refl n) x v
    have hPrep := W.preparation_run hCap p a b hp ψ hψ (Steane.replaceBits e x v)
    change ζ (Steane.replaceBits e x v) =
      (if (loader.before (Steane.replaceBits e x v)) ∘ W.localBank = b then
        ψ (Steane.replaceBits W.localBank (loader.before (Steane.replaceBits e x v)) a) else 0) at hPrep
    rw [he, cvqcPrivate2_replace_data_compiler W, HonestSourceEval.replaceComm W.localBank e (cvqcPrivate2_compiler_data_disjoint W)] at hPrep
    exact hPrep
  change runLayered (Steane.embedCircuit e c) ζ x = _
  rw [hBasis, Steane.runEmbedded_apply]
  have hInputs : (fun v => ζ (Steane.replaceBits e x v)) = fun v =>
      if z ∘ W.localBank = b then ψ (Steane.replaceBits e y v) else 0 := funext hPull
  rw [hInputs]
  by_cases h : z ∘ W.localBank = b
  · simp only [if_pos h]
    change _ = runLayered (Steane.embedCircuit e c) ψ y
    rw [Steane.runEmbedded_apply, hData]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero c) (x ∘ e)

private def cvqcPrivate2_keepData (L : Layout m n gates reports) (P : Qubits n → Bool) (ψ : QState m) : QState m :=
  fun x => if P (x ∘ dataWire L) then ψ x else 0

private theorem cvqcPrivate2_preparation_keeps_filter (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) (P : Qubits n → Bool) :
    cvqcPrivate2_keepData L P (runLayered (W.preparation hCap p) ψ) = runLayered (W.preparation hCap p) (cvqcPrivate2_keepData L P ψ) := by
  have hSeed (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : cvqcPrivate2_keepData L P ψ x = 0 := by
    simp only [cvqcPrivate2_keepData, hψ x hx, ite_self]
  funext x
  let loader := W.loader hCap
  let y := Steane.replaceBits W.localBank (loader.before x) a
  have hPsi := W.preparation_run hCap p a b hp ψ hψ x
  have hFilter := W.preparation_run hCap p a b hp _ hSeed x
  change (if P (x ∘ dataWire L) then runLayered (W.preparation hCap p) ψ x else 0) =
    runLayered (W.preparation hCap p) (cvqcPrivate2_keepData L P ψ) x
  rw [hPsi, hFilter]
  change (if P (x ∘ dataWire L) then (if (loader.before x) ∘ W.localBank = b then ψ y else 0) else 0) =
    (if (loader.before x) ∘ W.localBank = b then cvqcPrivate2_keepData L P ψ y else 0)
  have hData : y ∘ dataWire L = x ∘ dataWire L :=
    (cvqcPrivate2_replace_compiler_data W (loader.before x) a).trans (cvqcPrivate2_data_before loader x)
  simp only [cvqcPrivate2_keepData, hData]
  by_cases h : (loader.before x) ∘ W.localBank = b
  · simp only [h, if_true]
  · simp only [h, if_false, ite_self]

/-- The compiler acts as an independent preparation of classical workspace.
The remaining permutation copies the resolved native report and preserves
the entire shared quantum data register. -/
theorem CompilerWires.circuit_eq_prepared_data (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false)) :
    runLayered (W.circuit hCap p) ψ = fun x =>
      runLayered (W.preparation hCap p) (runLayered (Steane.embedCircuit (dataWire L) c) ψ)
        (routeBasis L report x) := by
  let E := fullEval c report
  let ζ := runLayered (W.preparation hCap p) ψ
  have hSupport (x : Qubits m) (hx : ζ x ≠ 0) : ¬reportDirty L x ∧
      installed L (evalWord E (le_refl n)) (evalRoute reports E (le_refl n)) x := by
    obtain ⟨hg, hr, ho, hgc, hrc⟩ := W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady x hx
    exact ⟨ho, hg, hr, hgc, hrc⟩
  have hψ (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : ψ x = 0 := by
    by_contra hy
    exact hx (hReady x hy).1
  have hRun : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  rw [hRun, circuit_eq_routed_native L c report hG ζ hSupport, W.preparation_commutes_data hCap p a b hp c ψ hψ]

/-- Conditioning on one physical reply keeps the exact native data
projection. The remaining transformations are classical workspace
preparation and writing the fixed reply into its separate report bank. -/
theorem CompilerWires.circuit_selected_padded_state (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (reply : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = reply then runLayered (W.circuit hCap p) ψ x else 0) =
      runLayered (W.preparation hCap p)
        (fun y => if desiredReport report (y ∘ dataWire L) = reply then
          runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0)
        (reportXorBasis L reply x) := by
  let E := fullEval c report
  let ζ := runLayered (W.preparation hCap p) ψ
  let η := runLayered (Steane.embedCircuit (dataWire L) c) ψ
  let ρ := runLayered (W.preparation hCap p) η
  let P (v : Qubits n) := decide (desiredReport report v = reply)
  have hψ (y : Qubits m) (hy : y ∘ W.localBank ≠ a) : ψ y = 0 := by
    by_contra h
    exact hy (hReady y h).1
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  have hζ (y : Qubits m) (hy : ζ y ≠ 0) : ¬reportDirty L y :=
    (W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady y hy).2.2.1
  have hρ (y : Qubits m) (hy : ρ y ≠ 0) : y ∘ reportWire L = fun _ => false := by
    have he : runLayered (Steane.embedCircuit (dataWire L) c) ζ = ρ :=
      W.preparation_commutes_data hCap p a b hp c ψ hψ
    apply embedded_report_clean L c ζ hζ y
    rw [he]
    exact hy
  rw [W.circuit_eq_prepared_data hCap p a b hp c report hG hOutput ψ hReady]
  change (if x ∘ reportWire L = reply then ρ (routeBasis L report x) else 0) = _
  rw [routeBasis_select_padded_report L report ρ hρ reply x]
  have hSelected : cvqcPrivate2_keepData L P η = fun y => if desiredReport report (y ∘ dataWire L) = reply then
      runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0 := by
    funext y
    simp only [cvqcPrivate2_keepData, P, decide_eq_true_eq, η]
  have hFilter := congrFun (cvqcPrivate2_preparation_keeps_filter W hCap p a b hp η hη P) (reportXorBasis L reply x)
  rw [hSelected] at hFilter
  simpa only [cvqcPrivate2_keepData, P, decide_eq_true_eq, reportXorBasis_data, ρ] using hFilter

/-- Conditioning on one physical reply keeps the exact native data
projection. The remaining transformations are classical workspace
preparation and writing the fixed reply into its separate report bank. -/
theorem CompilerWires.circuit_selected_state (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates) (hR : report.length = reports)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (reply : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = reply then runLayered (W.circuit hCap p) ψ x else 0) =
      runLayered (W.preparation hCap p)
        (fun y => if report.map (y ∘ dataWire L) = List.ofFn reply then
          runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0)
        (reportXorBasis L reply x) := by
  rw [W.circuit_selected_padded_state hCap p a b hp c report hG hOutput ψ hReady reply x]
  congr 1
  funext y
  have hReport := desiredReport_word (reports := reports) report (y ∘ dataWire L) hR.le
  rw [hR,Nat.sub_self,List.replicate_zero,List.append_nil] at hReport
  exact if_congr ((List.ofFn_injective.eq_iff).symm.trans (by rw [hReport])) rfl rfl

/-- A runtime program compiler that emits the exact installed records yields
exactly the same accepted Born mass as direct execution of the original
native circuit on the original shared data, for arbitrary input data. -/
theorem CompilerWires.report_mass (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates) (hR : report.length = reports)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (List.ofFn (x ∘ reportWire L)) then ‖runLayered (W.circuit hCap p) ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then
        ‖runLayered (Steane.embedCircuit (dataWire L) c) ψ x‖ ^ 2 else 0 := by
  let E := fullEval c report
  let η := runLayered (Steane.embedCircuit (dataWire L) c) ψ
  let ζ := runLayered (W.preparation hCap p) ψ
  let P (v : Qubits n) := accept (report.map v)
  have hSupport (x : Qubits m) (hx : ζ x ≠ 0) : ¬reportDirty L x ∧
      installed L (evalWord E (le_refl n)) (evalRoute reports E (le_refl n)) x := by
    obtain ⟨hg, hr, ho, hgc, hrc⟩ := W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady x hx
    exact ⟨ho, hg, hr, hgc, hrc⟩
  have hψ (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : ψ x = 0 := by
    by_contra hy
    exact hx (hReady x hy).1
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  have hRun : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  rw [hRun, circuit_report_mass L c report hG hR ζ hSupport, W.preparation_commutes_data hCap p a b hp c ψ hψ]
  have hBorn (φ : QState m) : bornWeight (cvqcPrivate2_keepData L P φ) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then ‖φ x‖ ^ 2 else 0 := by
    unfold bornWeight
    apply Finset.sum_congr rfl
    intro x _
    change ‖if P (x ∘ dataWire L) then φ x else 0‖ ^ 2 =
      if P (x ∘ dataWire L) then ‖φ x‖ ^ 2 else 0
    split <;> simp
  rw [← hBorn, ← hBorn, cvqcPrivate2_preparation_keeps_filter W hCap p a b hp η hη P]
  exact runLayered_preserves_born_weight ..

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveScheduleCompiler


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- All work cells reserved for future callbacks and report copies are clean. -/
def ready (blank : ℕ → Set (Fin tape)) (i : ℕ) (a : Qubits tape) : Prop :=
  ∀ j, i ≤ j → ∀ v ∈ blank j, a v = false

/-- A checked native response for one original optional prover step. -/
structure CompiledRound (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (step : Option (RoundStep P.n)) where
  circuit : Layered (P.n+tape)
  valid : ∀ l ∈ circuit, LayerOk l
  budget : ℕ
  cost : numInstr circuit ≤ budget
  run : ∀ a, ready blank i a → ∃ write : Outcome step → Qubits tape,
    (∀ raw, ready blank (i+1) (write raw) ∧ D.replay next initial (i+1) (write raw) =
      D.replay next initial i a++[(next (D.replay next initial i a),reply step raw)]) ∧
    ∀ ψ : QState P.n, runLayered circuit (withPacket ψ a) =
      ∑ raw : Outcome step, withPacket (response step (next (D.replay next initial i a)) ψ raw) (write raw)

/-- An omitted step needs no gates and still extends the classical replay
by the actual verifier message and the unique empty reply. -/
def compileOmitted (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (hi : P.steps[i]? = none) : D.CompiledRound next initial blank i none where
  circuit := []
  valid := by simp
  budget := 0
  cost := by simp [numInstr]
  run := by
    intro a h
    refine ⟨fun _ => a,?_,?_⟩
    · intro raw
      exact ⟨fun j hj p hp => h j (by omega) p hp,by simp only [replay,D.raw_none _ hi,reply]⟩
    · intro ψ
      change withPacket ψ a = ∑ _ : Unit, withPacket ψ a
      simp

/-- Compile a present step from an actual bounded classical callback.
Only the present work box and raw report cells can change, so future
freshness follows directly from the allocation. -/
noncomputable def compilePresent {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    {width : ℕ} (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape)
    (hSize : s.inW.length ≤ 2*cap) (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (hDstOff : ∀ p, D.dst i s hi p ∉ Set.range L.work)
    (hWork : ∀ p, L.work p ∈ blank i) (hScratch : ∀ p, scratch p ∈ blank i)
    (hReport : ∀ p, D.dst i s hi p ∈ blank i)
    (hFuture : ∀ j > i, ∀ p ∈ blank j, p ∉ Set.range L.work ∧ p ∉ Set.range (D.dst i s hi))
    (hPrior : ∀ j < i, ∀ (step : RoundStep P.n) (hj : P.steps[j]? = some step) p,
      D.dst j step hj p ∉ Set.range L.work)
    (hInitial : ∀ a b : Qubits tape,
      (∀ p, p ∉ Set.range L.work → p ∉ Set.range (D.dst i s hi) → b p = a p) → initial b = initial a)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hMessage : ∀ a, ready blank i a → f (instantiate (a ∘ L.source) w) = next (D.replay next initial i a)) :
    D.CompiledRound next initial blank i (some s) where
  circuit := adaptiveRoundIntoTape M s cap t L w scratch hSize hOff (D.dst i s hi)
  valid := adaptiveRoundIntoTape_valid M s cap t L w scratch hSize hOff (D.dst i s hi)
  budget := 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
    (s.inW.length*(3+35*(126*(s.inW.length+1)+92))+numInstr s.circ)+s.outW.length
  cost := adaptiveRoundIntoTape_numInstr_le M s cap t L w scratch hSize hOff (D.dst i s hi)
  run := by
    intro a h
    let dst := D.dst i s hi
    obtain ⟨b,hOutside,hRun⟩ := adaptiveRoundIntoTape_sum M s cap t L w scratch hSize hOff dst
      hDstOff a (fun p => h i le_rfl _ (hWork p)) (fun p => h i le_rfl _ (hScratch p))
      (fun p => h i le_rfl _ (hReport p)) hTime hCap
    have hPast (j : ℕ) (hj : j < i) (step : RoundStep P.n) (he : P.steps[j]? = some step)
        (p : Fin step.outW.length) : b (D.dst j step he p) = a (D.dst j step he p) := by
      let x := D.dst j step he p
      have hOffDst : x ∉ Set.range dst := fun ⟨q,hq⟩ => D.apart i j s step hi he (by omega) q p hq
      exact (Steane.replaceBits_outside dst b (fun _ => false) x hOffDst).symm.trans
        (hOutside (fun _ => false) x (hPrior j hj step he p) hOffDst)
    refine ⟨fun raw => Steane.replaceBits dst b raw,?_,?_⟩
    · intro raw
      refine ⟨?_,D.replay_record next initial i s hi a b raw (hInitial _ _ (hOutside raw)) hPast⟩
      intro j hj p hp
      obtain ⟨hOffWork,hOffDst⟩ := hFuture j (by omega) p hp
      exact (hOutside raw p hOffWork hOffDst).trans (h j (by omega) p hp)
    · intro ψ
      have hb := hRun ψ
      rw [hMessage a h] at hb
      change runLayered (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) (withPacket ψ a) =
        ∑ raw : Qubits s.outW.length, withPacket (response (some s) (next (D.replay next initial i a)) ψ raw) (Steane.replaceBits dst b raw)
      exact hb

/-- Use the declared physical circuit at every round. The witness for the
resulting classical tape is used only in its semantic specification. -/
noncomputable def assemble (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) : AdaptiveTapeSchedule P tape where
  next := next
  read := D.replay next initial
  ready := ready blank
  stage := fun i => (stage i).circuit
  update := fun i a => if h : ready blank i a then Classical.choose ((stage i).run a h) else fun _ => a
  advance := by
    intro i a h raw
    simpa only [dif_pos h] using (Classical.choose_spec ((stage i).run a h)).1 raw
  responseSum := by
    intro i a h ψ
    simpa only [dif_pos h] using (Classical.choose_spec ((stage i).run a h)).2 ψ

theorem assemble_valid (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) (i k : ℕ) :
    ∀ l ∈ (D.assemble next initial blank stage).circuit i k, LayerOk l :=
  (D.assemble next initial blank stage).circuit_valid i k (fun j _ _ => (stage j).valid)

theorem assemble_cost (next : Transcript → Str) (initial : Qubits tape → Transcript) (blank : ℕ → Set (Fin tape))
    (stage : ∀ i, D.CompiledRound next initial blank i P.steps[i]?) (i k : ℕ) :
    numInstr ((D.assemble next initial blank stage).circuit i k) ≤
      ∑ j ∈ Finset.range k, (stage (i+j)).budget := by
  rw [AdaptiveTapeSchedule.circuit_numInstr]
  exact Finset.sum_le_sum fun j _ => (stage (i+j)).cost

end AdaptiveRawTape

end QSampVerif.NativeFixedTranscript

end


