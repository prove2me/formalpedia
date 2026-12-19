-- Prove2me | Definitions.hex_7d.hex_b4.Def_CVQC_GraphStatePristineLowComparison
-- name    : CVQC_GraphStatePristineLowComparison
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:38:32.737423+00:00
-- url     : https://prove2.me/theorems/7db4a507-d0b1-5e7a-92ec-ead8f4d59585
-- title:
--   Pristine low comparison and source readout
-- statement:
--   The comparison of low-readout amplitudes, decompositions by marked answer and target cut, and mixed reference-mass bounds.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm.lean), [Lem_QSampVerif_ProtocolNativePristineLowComparison](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowComparison.lean), [Lem_QSampVerif_ProtocolNativePristineSourceReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSourceReadout.lean), [Lem_QSampVerif_ProtocolNativePristineTargetCuts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineTargetCuts.lean), [Lem_QSampVerif_ProtocolNativePristineSourceSectors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSourceSectors.lean), [Lem_QSampVerif_ProtocolNativePristineMixedReferenceMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMixedReferenceMass.lean), [Lem_QSampVerif_ProtocolNativePristineSourceReferenceBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSourceReferenceBound.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm.lean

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

import Definitions.hex_e3.hex_1f.Def_CVQC_GraphStatePristineLowCells
import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm


set_option autoImplicit false
set_option maxRecDepth 13300
set_option maxHeartbeats 5300000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The shared chart for one marked source term. Its raw windows, label
coordinates, and starting density are independent of the terminal test. -/
noncomputable def withNativeSourceCanonicalPristineChart {S : QFHEScheme} {B : Type*} (empty : B)
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
      (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
      (_anchor : ℕ → Fin 9) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
      (_hRequests : ∀ a, sourceRequestPrepares (request a) = pick)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (_hInput : 0 ≤ input)
      (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
      (_hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
      (Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel) → B) : B :=
  let coins (axes : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher
  let pick := rspIndexedChoice p.calibration p.modes.length p.defect (coins (fun _ _ => Z))
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  if hFull : windows.before.length = p.side*p.side then
    let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks := by
      exact (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1 i
    let request (a : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins a)
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    let ψ := zeroState P.n
    let input := Matrix.vecMulVec ψ (star ψ)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    read pick marks hFull (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput modes hMarked initial
  else empty

/-- Canonical marked-term orientation components on the exact tag law. -/
noncomputable def nativeSourceCanonicalPristineLowParts {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × ℝ :=
  withNativeSourceCanonicalPristineChart (0,0) P p N hK setupCoins cipher anchor T f
    fun pick marks hFull kept req hReq input hInput modes hMarked initial =>
      nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept req hReq input hInput t effect modes hMarked initial

/-- Each admitted raw orientation carries the original retained path,
the agreement of its marked sites, and its complete checked labels. -/
abbrev NativeSourceCanonicalBranchReader {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (B : Type*) :=
  ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (_hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes),
  p.side*p.side ≤ (path.log (p.side*p.side)).retained.length →
  (Fin (p.side*p.side) → Bool) → (Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel) →
  RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B

/-- Sum the low source term before evaluating its terminal trace. -/
noncomputable def nativeSourceCanonicalPristineLowReadout {S : QFHEScheme} {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) : B :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    fun pick marks hFull kept req hReq input hInput modes hMarked initial =>
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept req hReq modes hMarked initial fun path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull modes hMarked path hKeep)

theorem nativeSourceCanonicalPristineLowReadout_map {S : QFHEScheme} {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) (g : B →ₗ[ℝ] D) :
    g (nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read) =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
          g (read pick marks hFull modes hMarked path hKeep s a log ρ)) := by
  unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · rw [nativeSourcePristineLowFold_map]
    simp only [NativeSourceLowFixedPath.smallOrientationFold_map]
  · exact map_zero g

/-- A classification of the actual raw source paths partitions their
signed readout without changing the weight or phase of any branch. -/
theorem nativeSourceCanonicalPristineLowReadout_split {S : QFHEScheme} {B I : Type*}
    [AddCommMonoid B] [Module ℝ B] [Fintype I] [DecidableEq I]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (classify : NativeSourceCanonicalBranchReader (S := S) P p N I)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      ∑ i : I, nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
          if classify pick marks hFull modes hMarked path hKeep s a log ρ = i then
            read pick marks hFull modes hMarked path hKeep s a log ρ else 0) := by
  let eval (i : I) : (I → B) →ₗ[ℝ] B := LinearMap.proj i
  let total : (I → B) →ₗ[ℝ] B := ∑ i, eval i
  let tag : NativeSourceCanonicalBranchReader (S := S) P p N (I → B) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ i =>
      if classify pick marks hFull modes hMarked path hKeep s a log ρ = i then
        read pick marks hFull modes hMarked path hKeep s a log ρ else 0
  let Y := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f tag
  have hTotal : total Y = nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read := by
    unfold Y
    rw [nativeSourceCanonicalPristineLowReadout_map]
    congr 1
    funext pick marks hFull modes hMarked path hKeep s a log ρ
    simp only [total, eval, tag, LinearMap.sum_apply, LinearMap.proj_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← hTotal]
  simp only [total,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f tag (eval i)

/-- The proposed answer word reads the original retained raw reply at
each marked source position. Unmarked and trailing replies do not
enter the proposal. -/
def nativeSourceCanonicalMarkedAnswers {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (T : Finset (Fin p.modes.length)) : NativeSourceCanonicalBranchReader (S := S) P p N (↥T → Qubits 9) :=
  fun _ _ hFull modes _ path _ _ _ _ _ i =>
    let j := Fin.cast (hK.trans hFull.symm) i.val
    nativeSourceLowActiveKeptLabel (modes j) (path.raw j).2

/-- Reconstructing the marked answer word costs exactly one factor
of 512 for each marked original source position. -/
theorem nativeSourceCanonicalPristineLowReadout_answer_reconstruction {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    let record := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      (512 : ℝ)^T.card • (((512 : ℝ)^T.card)⁻¹ • ∑ guess : ↥T → Qubits 9,
        nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
          (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if record pick marks hFull modes hMarked path hKeep s a log ρ = guess then
              read pick marks hFull modes hMarked path hKeep s a log ρ else 0)) := by
  intro record
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  exact nativeSourceCanonicalPristineLowReadout_split P p N hK setupCoins cipher reference anchor t T f record read

/-- The graph orientation uses the actual copied source bits at the
pristine sites. The submitted orientation of a marked site is erased. -/
def nativeSourceCopiedOrientation {r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (s : Fin (r*r) → Bool) (v : RSPTagVertex r) : Bool :=
  if v ∈ marks then false else s (rspTagVertexOrder r v)

def nativeSourceCanonicalMajority {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) : NativeSourceCanonicalBranchReader (S := S) P p N Bool :=
  fun _ marks _ _ _ _ _ s _ _ _ => nativeSourceMajority p.side marks (nativeSourceCopiedOrientation marks s)

/-- Only the admitted small-minority paths need an identity between
the two physical continuation formulas. -/
theorem nativeSourceCanonicalPristineLowReadout_congr {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (left right : NativeSourceCanonicalBranchReader (S := S) P p N B)
    (agree : ∀ pick marks hFull modes hMarked path hKeep s a log ρ,
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      left pick marks hFull modes hMarked path hKeep s a log ρ =
      right pick marks hFull modes hMarked path hKeep s a log ρ) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f left =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f right := by
  unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · simp only [nativeSourcePristineLowFold]
    refine Finset.sum_congr rfl fun path _ => congrArg (_ • ·) ?_
    simp only [NativeSourceLowFixedPath.smallOrientationFold]
    refine Finset.sum_congr rfl fun s hs => congrArg (_ • ·) ?_
    apply Finset.sum_congr rfl
    intro a _
    apply agree
    exact (Finset.mem_filter.mp hs).2
  · rfl

theorem nativeSourceCanonicalPristineLowParts_re {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f effect).2 =
    (nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
      (fun _ _ _ _ _ _ _ _ _ log ρ => (effect log * ρ).trace)).re := by
  unfold nativeSourceCanonicalPristineLowParts nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · exact nativeSourcePristineLowParts_re P S p.security p.depth _ reference _ _ (sourceFirstDecoder p.evalCode)
      _ _ _ _ _ _ effect _ _ _
  · rfl

/-- The canonical exact-tag small-minority term has one output independent
of the weight applied to the accepted original verifier words. -/
theorem protocolNativeCanonicalPristineLowParts_weighted {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) {O : Type*} [Fintype O] [DecidableEq O]
    (V : ClassicalVerifier) (x later : Str) (decode : Str → Option O) (weight : O → ℝ) :
    let read (w : O → ℝ) := (nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f
      (protocolGroupedSourceEffect S p V x P decode w later)).2
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro read
  let coins := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher
  let pick := rspIndexedChoice p.calibration p.modes.length p.defect coins
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  by_cases hFull : windows.before.length = p.side*p.side
  · let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1 i
    let request (a : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins a) cipher)
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    let ψ := zeroState P.n
    let input := Matrix.vecMulVec ψ (star ψ)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    have hRead (w : O → ℝ) : read w = (nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput t
        (protocolGroupedSourceEffect S p V x P decode w later) modes hMarked initial).2 := by
      unfold read nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    simp only [hRead]
    exact protocolNativePristineLowParts_weighted P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
      (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput t p V x later decode weight modes hMarked initial
  · have hZero (w : O → ℝ) : read w = 0 := by
      unfold read nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    simp only [hZero,mul_zero,Finset.sum_const_zero]

/-- The copied reference on the original checked-label chart of a fixed
canonical marked family and private setup. A source shortage contributes
zero, as in the signed source amplitude. -/
noncomputable def nativeSourceCanonicalPristineReferenceMass {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) : ℝ :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    (fun pick marks hFull kept request hRequest input hInput modes hMarked initial =>
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept request hRequest modes hMarked initial
        (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep input hInput marks
          p.calibration p.defect p.modes.length right))

/-- The exact private tag law bounds the Bell minority contribution
of a canonical marked family at each setting of the remaining original
setup. The two endpoint payoffs use the physical source-only score. -/
theorem protocolNativePristineLowMarkedTerm
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side) (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K))
      (f : ↥T → SourceDefectFamily), T.card < p.defect →
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let value (axes : Fin N → Fin 8 → Axis) :=
      nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
        (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect
    let law (axes : Fin N → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (axes i)
    let endpoint (right : Bool) := ∑ axes : Fin N → Fin 8 → Axis, law axes * (value axes).2 right
    let parts := nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f effect
    let copiedReference := nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f
    (∑ axes : Fin N → Fin 8 → Axis, law axes * (value axes).1) = parts.1+parts.2 ∧
      (∀ right, 0 ≤ endpoint right) ∧
      |parts.1| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*T.card) *
        Real.sqrt (endpoint false) * Real.sqrt (endpoint true) ∧
      ∀ right, endpoint right = copiedReference right := by
  intro x K N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds hK
    setupCoins cipher reference anchor t T f hT effect value law endpoint parts copiedReference
  let coins (axes : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher
  let pick := rspIndexedChoice p.calibration K p.defect (coins (fun _ _ => Z))
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  have hClock (axes : Fin N → Fin 8 → Axis) :
      rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (coins axes)) K N = windows := by
    have h := (nativeSourceOriginalTagSetup_controls setupCoins axes (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    change rspIndexedChoice p.calibration K p.defect (coins axes) = pick at h
    rw [h,hK]
  by_cases hFull : windows.before.length = p.side*p.side
  · let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    let mode (i : Fin windows.before.length) := (modes i).elim (.inl true) Sum.inr
    have hGraph := nativeSourceLowCanonicalGraphFamily (d := p.defect) pick hK hFull T hT f
    have hCard : marks.card = T.card := hGraph.1
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks := hGraph.2.1 i
    have hMode (i : Fin windows.before.length) :
        mode i = nativeSourceCanonicalMode p.defect T f (Fin.cast hLen i) := hGraph.2.2 i
    let ψ := zeroState P.n
    have hψ : 0 ≤ Matrix.vecMulVec ψ (star ψ) := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let request (axes : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins axes)
    let paired (axes : Fin N → Fin 8 → Axis) :=
      nativeSourceMarkedPairWindows P S p.security p.depth windows keptAnchor (sourceFirstDecoder p.evalCode)
        (fun j _ => request axes j)
        (nativeWindowChoice reference (sourceFirstDecoder p.evalCode) keptAnchor (nativeSourceWindowKeptAxes windows (request axes)))
        ψ ψ mode
    let payoff (axes : Fin N → Fin 8 → Axis) := nativeSourceHistoryObservable P.n windows.before.length
      (fun h => effect (nativeSourceGroupedLog K (request axes) h))
      (nativeSourcePairedDensity P.n windows.before.length (paired axes))
    let positive (axes : Fin N → Fin 8 → Axis) (right : Bool) :=
      nativeSourcePairedSideMass (nativeSourcePassEffect P.n K p.calibration p.defect (request axes)) (paired axes) right
    have hValue (axes : Fin N → Fin 8 → Axis) : value axes = (payoff axes,positive axes) :=
      nativeSourceCanonicalLowPayoffs_atWindows S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode
        anchor (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect
        windows (hClock axes) hLen mode hMode
    have hAvg := protocolNativePristineLowAverage hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base p hP
      advice packetSize data gates reports hPackets hReports hNine hStop hRounds setupCoins cipher pick hK rfl
      hFull marks keptAnchor reference t modes hMarked initial ψ hψ
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    have hParts : parts = nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) keptAnchor request hRequests (Matrix.vecMulVec ψ (star ψ)) hψ t effect modes hMarked initial := by
      unfold parts nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    have hCopied (right : Bool) : copiedReference right =
        nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
          keptAnchor request hRequests modes hMarked initial
          (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep (Matrix.vecMulVec ψ (star ψ)) hψ marks
            p.calibration p.defect K right) := by
      unfold copiedReference nativeSourceCanonicalPristineReferenceMass withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    rw [hParts]
    simp only [endpoint,hValue,← hCard]
    exact ⟨hAvg.1,hAvg.2.1,hAvg.2.2.1,fun right => (hAvg.2.2.2 right).trans (hCopied right).symm⟩
  · have hZero (axes : Fin N → Fin 8 → Axis) : value axes = (0,fun _ => 0) := by
      have hShort : windows.before.length ≠ K := fun he => hFull (he.trans hK)
      change nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
        (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect = _
      unfold nativeSourceCanonicalLowPayoffs nativeSourceLowPayoffsAtRequest
      rw [dif_neg (fun h => hShort ((congrArg (fun w : RSPKeepWindows => w.before.length) (hClock axes)).symm.trans h))]
    have hParts : parts = (0,0) := by
      unfold parts nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    have hCopied (right : Bool) : copiedReference right = 0 := by
      unfold copiedReference nativeSourceCanonicalPristineReferenceMass withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    rw [hParts]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [hZero,mul_zero,Finset.sum_const_zero,add_zero]
    · intro right
      simp only [endpoint,hZero,mul_zero,Finset.sum_const_zero,le_refl]
    · simp only [endpoint,hZero,mul_zero,Finset.sum_const_zero,abs_zero,Real.sqrt_zero,le_refl]
    · intro right
      simp only [endpoint,hZero,hCopied,mul_zero,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLowComparison


set_option autoImplicit false
set_option maxRecDepth 13800
set_option maxHeartbeats 5800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The exact accepted small-minority part on one original non-source
tape. Each canonical marked family has its signed source coefficient. -/
noncomputable def protocolNativePristineLowValue {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let t := 256*(p.defect : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin p.modes.length)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) *
      (w*∑ b : B, (nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f effect).2)

/-- Keep each signed source trace complex across the full marked expansion. -/
noncomputable def protocolNativePristineLowAmplitude {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ) : ℂ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let t := 256*(p.defect : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin p.modes.length)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) •
      (w • ∑ b : B, nativeSourceCanonicalPristineLowReadout P p N hK b cipher reference anchor t T f
        (fun _ _ _ _ _ _ _ _ _ => read))

theorem protocolNativePristineLowValue_re {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    protocolNativePristineLowValue P p N hK reference anchor cipher effect =
      (protocolNativePristineLowAmplitude P p N hK reference anchor cipher (fun log ρ => (effect log * ρ).trace)).re := by
  simp only [protocolNativePristineLowValue, protocolNativePristineLowAmplitude, Complex.re_sum, Complex.smul_re, smul_eq_mul,
    nativeSourceCanonicalPristineLowParts_re]

/-- The signed canonical consistent-orientation output is common to
all weighted tests of the original verifier's accepted words. -/
theorem protocolNativePristineLowValue_weighted {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    {O : Type*} [Fintype O] [DecidableEq O] (V : ClassicalVerifier) (x later : Str)
    (decode : Str → Option O) (weight : O → ℝ) :
    let E (w : O → ℝ) := protocolGroupedSourceEffect S p V x P decode w later
    let read (w : O → ℝ) := protocolNativePristineLowValue P p N hK reference anchor cipher (E w)
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro E read
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let K := p.modes.length
  let d := p.defect
  let t := 256*(d : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let indicator (o i : O) : ℝ := if i = o then 1 else 0
  let eval : (O → ℝ) →ₗ[ℝ] ℝ := ∑ o : O, weight o • LinearMap.proj o
  have he (g : O → ℝ) : eval g = ∑ o : O, weight o * g o := by
    simp only [eval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  let term (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (w : O → ℝ) :=
    (nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f (E w)).2
  have hTerm (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
      term b T f weight = eval (fun o => term b T f (indicator o)) := by
    rw [he]
    exact protocolNativeCanonicalPristineLowParts_weighted P p N hK b cipher reference anchor t T f V x later decode weight
  change read weight = ∑ o : O, weight o * read (indicator o)
  rw [← he]
  have hRead : (fun o => read (indicator o)) = ∑ j ∈ Finset.range d,
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        coeff T f • (w • ∑ b : B, fun o => term b T f (indicator o)) := by
    funext o
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hRead]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
    coeff T f * (w*∑ b : B, term b T f weight)) = _
  simp only [hTerm]

/-- The original rounded low-source average is close to its physical
consistent-orientation output. The discarded Bell term uses the
calibrated original moment after the exact axis replacement. -/
theorem protocolNativePristineLowComparison
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let d := p.defect
    let N := rspAttemptCount p.calibration K d
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side), 0 < d → d ≤ K →
    ∀ (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth),
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    (∀ (θ : Setup) (tape : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ tape (fun _ => a)).message S reference
        p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ (error roundingPos roundingSigned : ℝ), 0 ≤ error → 0 ≤ roundingPos →
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let pay (c : SourceCounters N K d) := if rspMarkedAccepted p.calibration K d c.keeps.val c.tests.val c.wins.val c.aborted
      then Real.exp (s*c.failures.val) else 0
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits) d
      (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration d p.security p.depth
        p.modes p.evalCode cap anchor pay) ≤ Real.exp ((101/100 : ℝ)*d)+error) →
    (2*Real.exp (s*d))*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ roundingPos →
    2*(1+63*(K : ℝ))^d*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ roundingSigned →
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let cipher (i : Fin N) := (baseline i).1
    let value (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
      nativeSourceCanonicalLowPayoffs S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
        θ cipher T f effect
    let rounded := (Fintype.card Setup : ℝ)⁻¹ * (∑ θ : Setup,
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * (value θ T f).1)
    |rounded-protocolNativePristineLowValue P p N hK reference anchor cipher effect| ≤
      Real.exp (-(315/100 : ℝ)*d)+error+roundingPos+roundingSigned ∧
      |rounded| ≤ (1+63*(K : ℝ))^d ∧
      ∀ (b : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily),
        T.card < d → ∀ right,
          nativeSourceCanonicalPristineReferenceMass P p N hK b cipher reference anchor T f right ∈ Set.Icc 0 1 := by
  intro x K d N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds
    hK hd hdK reference anchor baseline Setup hFit hTrial error roundingPos roundingSigned hError hRoundPos
    s pay hMoment hRoundBound hSignedBound effect cipher value rounded
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let A := Fin N → Fin 8 → Axis
  let e := nativeSourceSetupTagArraySplit p.bits N
  let axes (θ : Setup) (i : Fin N) := sampleRSPTagAxes p.bits ((e θ).2 i)
  let exactValue (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    value (nativeSourceSetupFromTagAxes p.bits N b a) T f
  have hRepresentative (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
      value θ T f = exactValue (e θ).1 (axes θ) T f := by
    have h := nativeSourceOriginalTagSetup_representative_request θ cipher cipher p.calibration d p.modes
    exact nativeSourceCanonicalLowPayoffs_congr S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
      θ _ cipher cipher T f effect h.1 h.2
  have hEffect (log : RSPAttemptLog) : (effect log).PosSemidef ∧ (1-effect log).PosSemidef := by
    have h := protocolGroupedSourceEffect_isEffect S p V x P decode weight hWeight later log
    unfold IndependentEnsembleHybrid.IsEffect at h
    let one₀ : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
      (@Matrix.one (Qubits P.n) ℂ (fun a b => Classical.propDecidable (a = b)) _ _).one
    have hd : (fun a b : Qubits P.n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Qubits P.n)) := by
      funext a b
      exact Subsingleton.elim _ _
    have hOne : one₀ = 1 :=
      congrArg (fun dec : DecidableEq (Qubits P.n) => (@Matrix.one (Qubits P.n) ℂ dec _ _).one) hd
    have hPositive : (one₀-effect log).PosSemidef := h.2
    rw [hOne] at hPositive
    exact ⟨h.1,hPositive⟩
  have hReject (log : RSPAttemptLog) : rspAttemptChecks p.calibration d K log = false → effect log = 0 := by
    apply protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later log
      hRounds (hPrior lam C)
    intro w hw
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length := by
      subst p
      exact hFront.sourceCoins_le_preparationOffset lam C base
    have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length base w.1 hb hw.2.1.symm
    exact hP.trans (congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) he)
  have hRanges (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (hT : T.card < d) :=
    nativeSourceCanonicalLowPayoffs_range S reference P p.calibration d p.security p.depth p.modes p.evalCode cap anchor
      θ baseline T f hT effect hEffect hReject (hFit θ (sourceStoppedCanonicalTape T f)) hTrial
  let signed (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := (exactValue b a T f).1
  let endpoint (right : Bool) (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := (exactValue b a T f).2 right
  let measure := nativeSourceExactTagSetupLinear p.bits N
  let m (right : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    if T.card < d then measure (fun b a => endpoint right b a T f) else 0
  let w := (Fintype.card B : ℝ)⁻¹
  let t := 256*(d : ℝ)
  let parts (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f effect
  let high (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := w*∑ b : B, (parts b T f).1
  let low (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := w*∑ b : B, (parts b T f).2
  let loss (T : Finset (Fin K)) := (24/25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t-8*T.card)
  have hMarkedTerm (setupCoins : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) :=
    protocolNativePristineLowMarkedTerm hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
      lam C base p hP advice packetSize data gates reports hPackets hReports hNine hStop hRounds hK
      setupCoins cipher reference anchor t T f ht
  have hReference (setupCoins : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) (right : Bool) :
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right ∈ Set.Icc 0 1 := by
    have h := hMarkedTerm setupCoins T f ht
    rw [← h.2.2.2 right]
    refine ⟨h.2.1 right,?_⟩
    let law (a : A) := ∏ i, sourceDiagnosticExactLaw (a i)
    change (∑ a : A, law a * endpoint right setupCoins a T f) ≤ 1
    calc
      _ ≤ ∑ a : A, law a :=
        Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => by
          unfold sourceDiagnosticExactLaw
          positivity) ((hRanges (nativeSourceSetupFromTagAxes p.bits N setupCoins a) T f ht).2.1 right).2
      _ = 1 := (nativeSourceTagProduct_probabilities N p.bits).1
  have hPart (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) :
      measure (fun b a => signed b a T f) = high T f+low T f ∧
      0 ≤ m false T f ∧ 0 ≤ m true T f ∧ |high T f| ≤ loss T * Real.sqrt (m false T f) * Real.sqrt (m true T f) := by
    let hb (b : B) := hMarkedTerm b T f ht
    simp only [m,if_pos ht]
    exact nativeSourceLowSetupPartition p.bits N (fun b a => signed b a T f)
      (fun b a => endpoint false b a T f) (fun b a => endpoint true b a T f) (fun b => (parts b T f).1)
      (fun b => (parts b T f).2) (loss T) (by unfold loss; positivity) (fun b => (hb b).1)
      (fun b => (hb b).2.1 false) (fun b => (hb b).2.1 true) (fun b => (hb b).2.2.1)
  have hm (right : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : 0 ≤ m right T f := by
    by_cases ht : T.card < d
    · cases right
      · exact (hPart T f ht).2.1
      · exact (hPart T f ht).2.2.1
    · simp only [m,ht,if_false,le_refl]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hdKReal : (d : ℝ) ≤ K := by exact_mod_cast hdK
  let r := (d : ℝ)/(2*K)
  have hr : r ∈ Set.Icc 0 1 := by
    refine ⟨by unfold r; positivity,?_⟩
    exact (div_le_one (by positivity : (0 : ℝ) < 2*K)).2 (by linarith only [hdKReal,hK0])
  have hs : 0 ≤ s := by
    unfold s
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ (div_pos hd0 hK0)).2
    have h := (div_le_one hK0).2 hdKReal
    linarith only [h]
  let tilt (right : Bool) (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
      Real.exp (s*nativeMarkedFamilyFailures T f right)
  have hMomentExact (right : Bool) :
      (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        tilt right j T f * m right T f) ≤ Real.exp ((101/100 : ℝ)*d)+(error+roundingPos) := by
    have h := nativeSourceExactLowEndpointMoment_le S reference right P p.calibration d p.security p.depth p.modes
      p.evalCode cap anchor hdK s hs hr (Real.exp ((101/100 : ℝ)*d)+error) roundingPos (endpoint right)
      (fun b a T f ht => (hRanges (nativeSourceSetupFromTagAxes p.bits N b a) T f ht).2.1 right)
      (fun θ T f ht => by
        change (exactValue (e θ).1 (axes θ) T f).2 right ≤ _
        rw [← hRepresentative θ T f]
        exact (hRanges θ T f ht).2.2 right)
      (hMoment right) hRoundBound
    rw [← add_assoc]
    refine le_of_eq_of_le ?_ h
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro T hT
    have ht : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    exact Finset.sum_congr rfl fun f _ => by simp only [m,if_pos ht]; rfl
  have hMinority := nativeSourceMinority_averagedTerms_le K d hd hdK (error+roundingPos) (add_nonneg hError hRoundPos)
    m high hm hMomentExact (fun T f ht => (hPart T f ht).2.2.2)
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let F (b : B) (a : A) := ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, coeff T f * signed b a T f
  let observed (θ : Setup) :=
    ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, coeff T f * (value θ T f).1
  have hObserved (θ : Setup) : |observed θ| ≤ (1+63*(K : ℝ))^d := by
    refine le_trans ?_ (nativeSourceLowCoefficientSum_le K d)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    have ht := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hRanges θ T f ht).1
  have hRoundedBound : |rounded| ≤ (1+63*(K : ℝ))^d := by
    let w := (Fintype.card Setup : ℝ)⁻¹
    have hw : 0 ≤ w := by unfold w; positivity
    change |w * ∑ θ : Setup, observed θ| ≤ _
    rw [abs_mul,abs_of_nonneg hw]
    calc
      _ ≤ w * ∑ _ : Setup, (1+63*(K : ℝ))^d :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => hObserved θ)) hw
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
        have hCard : (0 : ℝ) < Fintype.card Setup := by exact_mod_cast Fintype.card_pos (α := Setup)
        rw [inv_mul_cancel₀ hCard.ne',one_mul]
  have hRounded : rounded = (Fintype.card Setup : ℝ)⁻¹ * ∑ θ : Setup, F (e θ).1 (axes θ) := by
    apply congrArg (fun z : ℝ => (Fintype.card Setup : ℝ)⁻¹*z)
    apply Finset.sum_congr rfl
    intro θ _
    simp only [F,signed,← hRepresentative θ,coeff]
  have hApprox := (nativeSourceLowSignedTagRounding p.bits N K d signed
    (fun b a T f ht => (hRanges (nativeSourceSetupFromTagAxes p.bits N b a) T f ht).1)).trans hSignedBound
  have hApprox' : |rounded-measure F| ≤ roundingSigned := by
    rw [hRounded,show measure F = _ from nativeSourceExactTagSetupLinear_apply p.bits N F]
    exact hApprox
  have hF : F = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, coeff T f • (fun b a => signed b a T f) := by
    funext b a
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let H := ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, coeff T f * high T f
  let Y := protocolNativePristineLowValue P p N hK reference anchor cipher effect
  have hSplit : measure F = H+Y := by
    rw [hF]
    simp only [map_sum,map_smul,smul_eq_mul]
    have hY : Y = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, coeff T f * low T f := rfl
    rw [hY]
    unfold H
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro T hT
    have ht : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    apply Finset.sum_congr rfl
    intro f _
    rw [(hPart T f ht).1,mul_add]
  refine ⟨?_,hRoundedBound,hReference⟩
  change |rounded-Y| ≤ _
  rw [show rounded-Y = (rounded-measure F)+H by rw [hSplit]; ring]
  have hSize : |H| ≤ Real.exp (-(315/100 : ℝ)*d)+(error+roundingPos) := hMinority
  exact (abs_add_le _ _).trans ((add_le_add hApprox' hSize).trans_eq (by ring))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReadout


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale protocolPreparationGeometry

/-- Width of the original verifier's private source tape. -/
noncomputable def protocolNativeSourceCoinWidth (S : QFHEScheme) (b lam : ℕ) (C : TargetCircuit) : ℕ :=
  let μ := protocolScale lam C.encode.length
  protocolPreparationPublicAttempts lam C * rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)

/-- The literal verifier tape decomposes into the initial source coins
and all of the remaining original coins. -/
theorem protocolNativeSourceCoinWidth_le {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) :
    protocolNativeSourceCoinWidth S b lam C ≤ V.coinLen (commonInput lam C) := by
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hCount : protocolPreparationPublicAttempts lam C = rspAttemptCount p.calibration p.modes.length p.defect :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hSource : protocolNativeSourceCoinWidth S b lam C ≤ (offset x).length := by
    unfold protocolNativeSourceCoinWidth
    rw [hCount]
    exact hFront.sourceCoins_le_preparationOffset lam C []
  have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C []).2.2.2.2.1
  have hLength : (offset x).length = rspFrontPreparationOffset S p plans :=
    (congrArg List.length hOffset).trans List.length_replicate
  have hCoins : V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum := by
    rw [hCoin]
    exact (hFront lam C []).2.2.2.2.2.2.2.1
  exact hSource.trans (hLength.trans_le ((Nat.le_add_right _ _).trans_eq hCoins.symm))

/-- One fixed original post-source tape contributes the exact canonical
small-minority signed value with the chosen terminal weights. -/
noncomputable def protocolNativePristineSourceTailValue (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) : ℝ :=
  let x := commonInput lam C
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  protocolNativePristineLowValue (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s)) weight later)

/-- Each original continuation tape reads all terminal weights from the
same finite signed source output. -/
theorem protocolNativePristineSourceTailValue_weighted (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let value := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later
    value weight = ∑ o, weight o * value (fun i => if i = o then 1 else 0) := by
  intro value
  let x := commonInput lam C
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  exact protocolNativePristineLowValue_weighted (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    V x later (fun s => nativeOutputWord width (some s)) weight

/-- Average the canonical singleton output on the actual verifier tail.
This finite signed output is fixed before the terminal distinguisher. -/
noncomputable def protocolNativePristineSourceReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) : Qubits width → ℂ :=
  let tailWidth := V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C
  fun o => (((2 : ℝ)^tailWidth)⁻¹ * ∑ extra : Qubits tailWidth,
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra) (fun i => if i = o then 1 else 0) : ℝ)

/-- A terminal test of the common output is the average of its weighted
canonical values on the same original continuation tapes. -/
theorem acceptedExpectation_protocolNativePristineSourceReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (D : QDistinguisher) :
    let tailWidth := V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C
    let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) =
      ((2 : ℝ)^tailWidth)⁻¹ * ∑ extra : Qubits tailWidth,
        protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra)
          (fun o => D.accept (some (nativeOutputBits width o))) := by
  intro tailWidth Y
  rw [acceptedExpectation_nativeOutput]
  let probability := ((2 : ℝ)^tailWidth)⁻¹
  let weight (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let value (extra : Qubits tailWidth) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra)
  let rows (extra : Qubits tailWidth) (o : Qubits width) := value extra (fun i => if i = o then 1 else 0)
  have hWeighted (extra : Qubits tailWidth) : value extra weight = ∑ o, weight o * rows extra o :=
    protocolNativePristineSourceTailValue_weighted S b V suffix offset family lam C P reference width (List.ofFn extra) weight
  have hY (o : Qubits width) : (Y o).re = probability * ∑ extra, rows extra o := Complex.ofReal_re _
  change (∑ o, weight o*(Y o).re) = probability * ∑ extra, value extra weight
  rw [show (∑ o, weight o*(Y o).re) = probability * ∑ o, ∑ extra, weight o*rows extra o by
    simp only [hY,Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun extra _ => mul_left_comm ..]
  rw [Finset.sum_comm]
  exact congrArg (probability * ·) (Finset.sum_congr rfl fun extra _ => (hWeighted extra).symm)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineTargetCuts


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape

/-- The grouped signed source effect uses the literal front and target
cuts of any realizing original transcript. The same guard extends it
by zero on an unrealized source log. -/
theorem protocolGroupedSourceEffect_weightedTargetCuts
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str)
    (decode : Str → Option O) (weight : O → ℝ) (log : RSPAttemptLog) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := base.drop count
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolGroupedSourceEffect S p V x P decode weight later log =
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        let w := h.choose
        protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
      else 0 := by
  intro x plans p N count later hTime hTarget hAcceptFront hAcceptPrior
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · let w := h.choose
    have hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w := h.choose_spec
    have hLength : w.2.length = 2*N := hw.1
    have hBoundary : count ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
    have hPlans : plans = protocolRosterPlansFromTape lam C (offset x).length w.1 :=
      protocolRosterPlansFromTape_eq_of_drop lam C count (offset x).length base w.1 hBoundary hw.2.1.symm
    have hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) :=
      congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
    have hPre := (hFront lam C base).2.2.2.2.2.2.1
    have hFrontTime : 2*N ≤ front.rounds x := by
      change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hPre
      omega
    rw [dif_pos h]
    exact (hSuffix.groupedEffect_eq_literal P decode weight lam C p later log w.1 w.2 hp hw).trans
      (protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C w.1 (2*N) w.2 decode weight
        hLength hFrontTime hTime hTarget (hAcceptFront w.1) (hAcceptPrior w.1))
  · simp only [protocolGroupedSourceEffect,dif_neg h]

/-- On a fixed actual tail the canonical signed output can use the
weighted front and target cuts directly in each original source term. -/
theorem protocolNativePristineSourceTailValue_weightedTargetCuts
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let decode (s : Str) := nativeOutputWord width (some s)
    let E (log : RSPAttemptLog) := if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := h.choose
      protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
    else 0
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later weight =
      protocolNativePristineLowValue (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default) E := by
  intro x base plans p h N decode E hTime hTarget hAcceptFront hAcceptPrior
  let sourceWidth := protocolNativeSourceCoinWidth S b lam C
  let blank : Str := List.replicate sourceWidth false
  have hGeometry := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hCount : N = protocolPreparationPublicAttempts lam C :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeometry).2.symm
  have hSourceWidth : N*rspAttemptCoinWidth S p.security p.depth p.bits = sourceWidth := by
    rw [hCount]
    rfl
  have hBlank : blank.length = sourceWidth := List.length_replicate
  have hLater : base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later := by
    change (blank++later).drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later
    exact (congrArg (fun n => (blank++later).drop n) (hSourceWidth.trans hBlank.symm)).trans List.drop_left
  let actual (post : Str) := protocolGroupedSourceEffect S p V x P decode weight post
  let cut (post : Str) (log : RSPAttemptLog) := if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) post log w then
    let w := h.choose
    protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
  else 0
  have hAtBase : actual (base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)) =
      cut (base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)) := by
    funext log
    exact protocolGroupedSourceEffect_weightedTargetCuts hFront hSuffix P lam C base decode weight log
      hTime hTarget hAcceptFront hAcceptPrior
  have hEffect : actual later = E := (congrArg actual hLater.symm).trans (hAtBase.trans (congrArg cut hLater))
  let side : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  exact congrArg (@protocolNativePristineLowValue S P p side N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)) hEffect

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSourceSectors


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeFixedTranscript
open NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The independent marked answer words and the original majority flag
partition the literal signed source readout. Each summand still sees
the complete original retained log and its coherent density. -/
theorem nativeSourceCanonicalPristineLowReadout_answers_majority {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    let majority := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      ∑ b : Bool, ∑ word : ↥T → Qubits 9,
        nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
          (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
                answers pick marks hFull modes hMarked path hKeep s a log ρ) = (b,word)
            then read pick marks hFull modes hMarked path hKeep s a log ρ else 0) := by
  intro majority answers
  let classify : NativeSourceCanonicalBranchReader (S := S) P p N (Bool × (↥T → Qubits 9)) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      (majority pick marks hFull modes hMarked path hKeep s a log ρ,
        answers pick marks hFull modes hMarked path hKeep s a log ρ)
  have h := nativeSourceCanonicalPristineLowReadout_split P p N hK setupCoins cipher reference anchor t T f classify read
  rw [Fintype.sum_prod_type] at h
  exact h

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMixedReferenceMass


set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The mixed rectangular-operator budget of one fixed original
setup and marked family, summed over every original raw source cell. -/
noncomputable def nativeSourceCanonicalPristineMixedReferenceMass {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) : ℝ :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    (fun pick marks hFull kept request hRequest input hInput modes hMarked initial =>
      nativeSourcePristineMixedReferenceFold P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) kept request hRequest input hInput p.calibration p.defect right modes hMarked initial)

/-- The actual original source-only score gives exactly the mixed
operator budget of the same original marked setup. -/
theorem nativeSourceCanonicalPristineMixedReferenceMass_eq {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) :
    nativeSourceCanonicalPristineMixedReferenceMass P p N hK setupCoins cipher reference anchor T f right =
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right := by
  unfold nativeSourceCanonicalPristineMixedReferenceMass nativeSourceCanonicalPristineReferenceMass
  apply congrArg (withNativeSourceCanonicalPristineChart (0 : ℝ) P p N hK setupCoins cipher anchor T f)
  funext pick marks hFull kept request hRequest input hInput modes hMarked initial
  have hMixed := nativeSourcePristineLowFold_scoredMixedReference P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest input hInput p.calibration p.defect right modes hMarked initial
  let score (K : ℕ) := nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest modes hMarked initial
    (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep input hInput marks p.calibration p.defect K right)
  exact hMixed.symm.trans (congrArg score hK.symm)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReferenceBound


set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

/-- The positive reference used by the original marked graph arms
has unit budget on each actual source setup. The endpoint depends
only on the physical source score and requires no terminal test. -/
theorem protocolNativePristineMixedReferenceMass_range
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let d := p.defect
    let N := rspAttemptCount p.calibration K d
    let cap := V.msgBound x
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side) (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
      (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth)
      (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
    (∀ (θ : Fin N → RSPAttemptSetupCoins p.bits) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ (sourceStoppedCanonicalTape T f)
        (fun _ => a)).message S reference p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ right, nativeSourceCanonicalPristineMixedReferenceMass P p N hK setupCoins (fun i => (baseline i).1)
      reference anchor T f right ∈ Set.Icc 0 1 := by
  intro x K d N cap inst advice packetSize data gates reports hPackets hReport hNine hStop hRounds hK setupCoins
    reference anchor baseline T f hT hFit hTrial right
  let _ : NeZero p.side := inst
  let decode : Str → Option Unit := fun _ => none
  let weight : Unit → ℝ := fun _ => 0
  let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
  let effect := protocolGroupedSourceEffect S p V x P decode weight later
  let cipher (i : Fin N) := (baseline i).1
  have hZero (log : RSPAttemptLog) : effect log = 0 := by
    unfold effect protocolGroupedSourceEffect
    dsimp only
    split
    · simp only [nativeAcceptedWeightedEffect,weight,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
    · rfl
  have hEffect (log : RSPAttemptLog) : (effect log).PosSemidef ∧ (1-effect log).PosSemidef := by
    rw [hZero,sub_zero]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one⟩
  have hTerm := protocolNativePristineLowMarkedTerm hFront hProj hSuffix hPrior hCap hNext P decode weight
    (fun _ => ⟨le_rfl,zero_le_one⟩) lam C base p hP advice packetSize data gates reports hPackets hReport hNine
    hStop hRounds hK setupCoins cipher reference anchor 0 T f hT
  let A := Fin N → Fin 8 → Axis
  let law (a : A) := ∏ i, sourceDiagnosticExactLaw (a i)
  let value (a : A) := nativeSourceCanonicalLowPayoffs S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
      (nativeSourceSetupFromTagAxes p.bits N setupCoins a) cipher T f effect
  have hEndpoint : (∑ a : A, law a * (value a).2 right) =
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right :=
    hTerm.2.2.2 right
  rw [nativeSourceCanonicalPristineMixedReferenceMass_eq,← hEndpoint]
  refine ⟨hTerm.2.1 right,?_⟩
  calc
    _ ≤ ∑ a : A, law a := by
      refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right ?_ ?_
      · unfold law
        exact Finset.prod_nonneg fun i _ => by unfold sourceDiagnosticExactLaw; positivity
      · exact ((nativeSourceCanonicalLowPayoffs_range S reference P p.calibration d p.security p.depth p.modes p.evalCode cap
          anchor (nativeSourceSetupFromTagAxes p.bits N setupCoins a) baseline T f hT effect hEffect
          (fun h _ => hZero h) (hFit (nativeSourceSetupFromTagAxes p.bits N setupCoins a)) hTrial).2.1 right).2
    _ = 1 := (nativeSourceTagProduct_probabilities N p.bits).1

end QSampVerif.HNTest.NativeMeasurement

end


