-- Prove2me | Definitions.hex_01.hex_8a.Def_CVQC_OriginalRankedGraphAcceptedBranches
-- name    : CVQC_OriginalRankedGraphAcceptedBranches
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:59:45.958776+00:00
-- url     : https://prove2.me/theorems/018a2926-a62a-5a19-8a54-a4ca1208c272
-- title:
--   Accepted original ranked graph branches
-- statement:
--   The positive linear continuation, retained Four pad family, and ranked graph estimates from accepted branches through the union of exceptional events.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation.lean), [Lem_QSampVerif_ProtocolNativeGraphFourPadFamily](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourPadFamily.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphHighAccepted](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphHighAccepted.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphExceptionUnion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphExceptionUnion.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphFullUnion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphFullUnion.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation.lean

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

import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate5_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate5_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- All actual accepted outputs on a positive incoming graph density
are real and nonnegative. The original guarded Four, CCZ and target
continuation consumes at most the entering trace. -/
theorem protocolNativeTargetCutOutput_positive_trace {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) (ρ : cvqcPrivate5_Den P)
    (hρ : ρ.PosSemidef) :
    let result := protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ
    (∀ o, result o = ((result o).re : ℂ) ∧ 0 ≤ (result o).re) ∧
      acceptedL1 result ≤ ρ.trace.re := by
  intro result
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  let T := ProtocolNativeTargetCutPath front prior P lam C start
  let row (path : T) := protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path
  let out (path : T) := nativeAcceptedOutput P next output (prior.rounds x) (targetReadRounds lam C).length
    (row path).1 (row path).2
  have hResult (o : O) : result o = ∑ path : T, out path o :=
    protocolNativeTargetCutOutput_apply front prior V P lam C tape start history decode ρ o
  have hRow (a : T) : (row a).2.PosSemidef :=
    protocolNativeTargetCutTransfer_pos front prior V P lam C tape start history ρ hρ a
  have hNonnegative (a : T) (o : O) : 0 ≤ (out a o).re :=
    nativeAcceptedOutput_nonneg P next output _ _ (row a).1 (row a).2 (hRow a) o
  have hReal (a : T) (o : O) : out a o = ((out a o).re : ℂ) :=
    nativeAcceptedOutput_positive_real P next output _ _ (row a).1 (row a).2 (hRow a) o
  have hPositive (o : O) : result o = ((result o).re : ℂ) ∧ 0 ≤ (result o).re := by
    rw [hResult,Complex.re_sum]
    refine ⟨?_,Finset.sum_nonneg fun a _ => hNonnegative a o⟩
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => hReal a o
  refine ⟨hPositive,?_⟩
  have hNorm (o : O) : ‖result o‖ = (result o).re :=
    (congrArg norm (hPositive o).1).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hPositive o).2])
  simp only [acceptedL1,hNorm]
  simp only [hResult,Complex.re_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun a _ => nativeAcceptedOutput_total_le P next output _ _
    (row a).1 (row a).2 (hRow a)).trans
    (protocolNativeTargetCutTransfer_total_le front prior V P lam C tape start history ρ hρ)

/-- The exact graph selected-pad observer is either zero or its
physically realized original guarded continuation on the same density. -/
def ProtocolNativeSelectedGraphObserver {A O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ)) : Prop :=
  ∀ p, observe p = 0 ∨ ∃ (tape : Str) (history : Transcript),
    observe p = protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds (commonInput lam C)) history decode

theorem ProtocolNativeSelectedGraphObserver.trace_le {A O : Type*} [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (p : A → ZMod 2 × ZMod 2) (ρ : cvqcPrivate5_Den P) (hρ : ρ.PosSemidef) :
    acceptedL1 (observe p ρ) ≤ ρ.trace.re := by
  rcases hObserve p with h | ⟨tape,history,h⟩
  · rw [h]
    simpa only [LinearMap.zero_apply,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero] using
      (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  · rw [h]
    exact (protocolNativeTargetCutOutput_positive_trace front prior V P lam C tape _ history decode ρ hρ).2

/-- The authenticated selected-pad observer preserves positive output
coordinates, including its exact zero branch. -/
theorem ProtocolNativeSelectedGraphObserver.positive {A O : Type*} [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (p : A → ZMod 2 × ZMod 2) (ρ : cvqcPrivate5_Den P) (hρ : ρ.PosSemidef) (o : O) :
    observe p ρ o = ((observe p ρ o).re : ℂ) ∧ 0 ≤ (observe p ρ o).re := by
  rcases hObserve p with h | ⟨tape,history,h⟩
  · simp [h]
  · rw [h]
    exact (protocolNativeTargetCutOutput_positive_trace front prior V P lam C tape _ history decode ρ hρ).1 o

/-- Each literal retained-pad diagonal is a positive sum over the
original discarded clear and ciphertext rows. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_pos {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G : Matrix O ((I → Bool) × S) ℂ) (ψ : (I → Bool) × S → ℂ) (f : I → MBQCOriginalKeyCharacter) :
    (mbqcOriginalTerminalSelectedCoherentAt e τ p aux G G ψ ψ f f).PosSemidef := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,mbqcOriginalTerminalSelectedGauged]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

variable {P : Prover} {p : List MBQCCopyPlan} {A O S : Type*}
  [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The original selected resource diagonal at every admitted private
graph reply and selected terminal pad. -/
def selectedDiagonal (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate5_Rows p) (aux : Matrix S S ℂ)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) : cvqcPrivate5_Den P :=
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  let v := r.out u d
  let G := r.matrix hCols v
  mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux G G
    (v.clear ∘ E.symm) (v.clear ∘ E.symm) (F v.charge) (F v.charge)

/-- The complete original accepted output of a positive graph arm at
one literal raw record, with its selected observer on each fresh pad. -/
def selectedPositiveOutput (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate5_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
      observe a (r.selectedDiagonal hCols u selected aux d a)

/-- The exact admitted private graph replies and fresh selected pads
give a nonnegative real accepted output on each positive arm. -/
theorem selectedPositiveOutput_positive {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {decode : Str → Option O} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate5_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) (o : O) :
    let out := r.selectedPositiveOutput hCols u selected aux observe
    out o = ((out o).re : ℂ) ∧ 0 ≤ (out o).re := by
  intro out
  let U := NativeFramedOutcomes r.width r.accepts 0 r.count
  let W := A → ZMod 2 × ZMod 2
  let val (d : U) (a : W) := observe a (r.selectedDiagonal hCols u selected aux d a) o
  let c := (Fintype.card W : ℝ)⁻¹
  let z := ∑ d : U, c * ∑ a : W, (val d a).re
  have hCell (d : U) (a : W) : val d a = ((val d a).re : ℂ) ∧ 0 ≤ (val d a).re :=
    hObserve.positive a _ (mbqcOriginalTerminalSelectedCoherentAt_pos _ _ _ _ _ _ _) o
  have hz : 0 ≤ z := Finset.sum_nonneg fun d _ => mul_nonneg (by unfold c; positivity)
    (Finset.sum_nonneg fun a _ => (hCell d a).2)
  have hOut : out o = (z : ℂ) := by
    simp only [out,selectedPositiveOutput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ d : U, ((Fintype.card W : ℂ)⁻¹ * ∑ a : W, val d a)) = (z : ℂ)
    simp only [z,c,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun d _ => congrArg (fun x => (Fintype.card W : ℂ)⁻¹ * x) ?_
    exact Finset.sum_congr rfl fun a _ => (hCell d a).1
  rw [hOut,Complex.ofReal_re]
  exact ⟨rfl,hz⟩

private theorem cvqcPrivate5_acceptedL1_sum_le {I O' : Type*} [Fintype I] [Fintype O'] (val : I → O' → ℂ) :
    acceptedL1 (∑ i, val i) ≤ ∑ i, acceptedL1 (val i) := by
  simp only [acceptedL1,Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun o _ => norm_sum_le _ _

private theorem cvqcPrivate5_acceptedL1_nonnegScale {O' : Type*} [Fintype O'] (x : O' → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    acceptedL1 ((c : ℂ) • x) = c * acceptedL1 x := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

/-- The actual positive continuation can only lower the selected
terminal trace at the fixed raw original graph record. -/
theorem selectedPositiveOutput_le {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {decode : Str → Option O} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate5_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate5_Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) :
    acceptedL1 (r.selectedPositiveOutput hCols u selected aux observe) ≤ r.selectedTrace hCols u selected aux := by
  let c := (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let val (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :=
    r.selectedDiagonal hCols u selected aux d a
  have hCell (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :
      acceptedL1 (observe a (val d a)) ≤ (val d a).trace.re :=
    hObserve.trace_le a _ (mbqcOriginalTerminalSelectedCoherentAt_pos _ _ _ _ _ _ _)
  change acceptedL1 (∑ d, (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a, observe a (val d a)) ≤
    ∑ d, c * ∑ a, (val d a).trace.re
  rw [show (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ = (c : ℂ) by
    simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
  refine (cvqcPrivate5_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [cvqcPrivate5_acceptedL1_nonnegScale _ c hc]
  exact mul_le_mul_of_nonneg_left
    ((cvqcPrivate5_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun a _ => hCell d a)) hc

end

end QSampVerif.MBQCOriginalRankedGraphRecord

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPadFamily


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open TrapCode TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev cvqcPrivate7_Letter := ZMod 2 × ZMod 2
private abbrev cvqcPrivate7_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate7_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

/-- The original authenticated representatives of the full selected
pad fiber, with the linear observer evaluated on their literal
complete preparation-front histories. -/
def ProtocolNativeOriginalGraphPadFamily
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ((cvqcPrivate7_Rows v d (cvqcPrivate7_Jobs lam C) → cvqcPrivate7_Letter) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
      (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)) → Prop :=
  fun observe =>
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let cut := front.rounds x
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    ∀ table : cvqcPrivate7_Rows v d (cvqcPrivate7_Jobs lam C) → cvqcPrivate7_Letter,
      ∃ (tape : Str) (history : Transcript)
        (R : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (cvqcPrivate7_Jobs lam C) tapes
          (protocolCCZRecordedKeys S V lam C boundary tape history p)),
      tape.drop boundary = reference.drop boundary ∧ history.length = cut ∧
      (front.output (front.view x tape history)).isSome = true ∧
      R.originalRosterSelectedGraphPadTable = table ∧
      observe table = protocolNativeTargetCutOutput front prior V P lam C tape cut history decode

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHighAccepted


set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate9_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate9_Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev cvqcPrivate9_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem cvqcPrivate9_acceptedL1_sum_le {I O : Type*} [Fintype I] [Fintype O] (val : I → O → ℂ) :
    acceptedL1 (∑ i, val i) ≤ ∑ i, acceptedL1 (val i) := by
  simp only [acceptedL1,Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun o _ => norm_sum_le _ _

private theorem cvqcPrivate9_acceptedL1_scale {O : Type*} [Fintype O] (x : O → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    acceptedL1 ((c : ℂ) • x) = c * acceptedL1 x := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

private theorem cvqcPrivate9_rankedRead_sum_bound {I J R C O : Type*}
    [Fintype I] [Fintype J] [Fintype R] [Fintype C] [Fintype O]
    (high : I → Prop) [DecidablePred high] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Y : I → J → R → C → O → ℂ) (trace : I → J → R → C → ℝ)
    (h : ∀ i j r c, acceptedL1 (Y i j r c) ≤ trace i j r c) :
    acceptedL1 (∑ i, ∑ j, if high i then (a : ℂ) • (∑ r, (b : ℂ) • ∑ c, Y i j r c) else 0) ≤
      ∑ i, ∑ j, if high i then a * (∑ r, b * ∑ c, trace i j r c) else 0 := by
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hHigh : high i
  · rw [if_pos hHigh,if_pos hHigh,cvqcPrivate9_acceptedL1_scale _ a ha]
    apply mul_le_mul_of_nonneg_left _ ha
    refine (cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [cvqcPrivate9_acceptedL1_scale _ b hb]
    exact mul_le_mul_of_nonneg_left ((cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun c _ => h i j r c)) hb
  · simp only [if_neg hHigh,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,le_refl]

/-- The original high graph event on a positive Fourier arm remains
bounded after the actual guarded verifier continuation. Both the
ranked private average and every original raw reply are retained. -/
theorem originalRankedPreparationGraphHighAccepted_le {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ cvqcPrivate9_Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)]
      (observe : record.Hist → record.Tail → Equiv.Perm (Fin m) → (Fin m → Bool) →
        (A → ZMod 2 × ZMod 2) → cvqcPrivate9_Den P →ₗ[ℂ] (O → ℂ)),
    (∀ f t r c, active r c → ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe f t r c)) →
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support (f : record.Hist) := originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli
    let output (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput
        (columns r c) (w r c) (selected r c) aux (observe f t r c) else 0
    let exceptional := ∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
      (m.factorial : ℂ)⁻¹ • (∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c, output f t r c) else 0
    acceptedL1 exceptional ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (cvqcPrivate9_Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ observe hObserve hCipher hCharge hClear hTouched
    support output exceptional
  let a := (m.factorial : ℝ)⁻¹
  let b := ((2 : ℝ)^m)⁻¹
  let trace (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
    if active r c then ((record.onHistory f t).transport (geom r c)).selectedTrace
      (columns r c) (w r c) (selected r c) aux else 0
  have hCell (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :
      acceptedL1 (output f t r c) ≤ trace f t r c := by
    by_cases h : active r c
    · unfold output trace
      rw [if_pos h,if_pos h]
      exact ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput_le (columns r c) (w r c)
        (selected r c) aux (observe f t r c) (hObserve f t r c h)
    · simp only [output,trace,if_neg h,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,le_refl]
  have hOutput : acceptedL1 exceptional ≤
      ∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
        a * (∑ r, b * ∑ c, trace f t r c) else 0 := by
    have h := cvqcPrivate9_rankedRead_sum_bound (fun f : record.Hist => threshold ≤ (support f).card)
      (a := a) (b := b) (by unfold a; positivity) (by unfold b; positivity) output trace hCell
    simpa only [exceptional,a,b,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat]
      using h
  exact hOutput.trans (originalRankedPreparationGraphHighTrace_le P cap start kind v ell bits π before after order
    baseRank baseColors marks η hη aux threshold record u w selected columns active hCipher hCharge hClear hTouched)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphExceptionUnion


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 10600

namespace QSampVerif.HNTest.NativeMeasurement

open scoped Classical

private theorem cvqcPrivate13_graphAcceptedL1_ofPositive {R O : Type*} [Fintype R] [Fintype O]
    (row : R → O → ℂ) (mass : R → ℝ) (hMass : ∀ i, 0 ≤ mass i)
    (hRow : ∀ i o, row i o = ((row i o).re : ℂ) ∧ 0 ≤ (row i o).re)
    (gate : R → Bool) :
    acceptedL1 (∑ i, if gate i then (mass i : ℂ) • row i else 0) =
      ∑ i, if gate i then mass i * ∑ o, (row i o).re else 0 := by
  let a (i : R) (o : O) := if gate i then mass i * (row i o).re else 0
  have hA (i : R) (o : O) : 0 ≤ a i o := by
    unfold a
    split
    · exact mul_nonneg (hMass i) (hRow i o).2
    · exact le_rfl
  have he (i : R) (o : O) : (if gate i then (mass i : ℂ) • row i else 0) o = (a i o : ℂ) := by
    unfold a
    by_cases hi : gate i
    · rw [if_pos hi,if_pos hi]
      simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      exact congrArg ((mass i : ℂ) * ·) (hRow i o).1
    · simp only [if_neg hi,Pi.zero_apply,Complex.ofReal_zero]
  simp only [acceptedL1,Finset.sum_apply,he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => hA i _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold a
  by_cases hi : gate i
  · simp only [if_pos hi,Finset.mul_sum]
  · simp only [if_neg hi,Finset.sum_const_zero]

/-- The complete positive accepted graph exception is the union of all
original job tests. Each test is charged once using its own exact
conditional rank and color estimate. -/
theorem originalAcceptedGraphHigh_union_le {R O J : Type*} [Fintype R] [Fintype O] [Fintype J]
    (row : R → O → ℂ) (mass : R → ℝ) (hMass : ∀ i, 0 ≤ mass i)
    (hRow : ∀ i o, row i o = ((row i o).re : ℂ) ∧ 0 ≤ (row i o).re)
    (high : J → R → Bool) (bound : J → ℝ)
    (hBound : ∀ j, acceptedL1 (∑ i, if high j i then (mass i : ℂ) • row i else 0) ≤ bound j) :
    acceptedL1 (∑ i, if (∃ j, high j i = true) then (mass i : ℂ) • row i else 0) ≤ ∑ j, bound j := by
  let v (i : R) := mass i * ∑ o, (row i o).re
  have hv (i : R) : 0 ≤ v i := mul_nonneg (hMass i) (Finset.sum_nonneg fun o _ => (hRow i o).2)
  have hh (j : J) : (∑ i, if high j i then v i else 0) ≤ bound j :=
    (cvqcPrivate13_graphAcceptedL1_ofPositive row mass hMass hRow (high j)).symm.le.trans (hBound j)
  have hUnion : acceptedL1 (∑ i, if (∃ j, high j i = true) then (mass i : ℂ) • row i else 0) =
      ∑ i, if (∃ j, high j i = true) then v i else 0 := by
    simpa [v] using cvqcPrivate13_graphAcceptedL1_ofPositive row mass hMass hRow (fun i => decide (∃ j, high j i = true))
  rw [hUnion]
  calc
    _ ≤ ∑ i : R, ∑ j : J, if high j i then v i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      have hTerm (j : J) : 0 ≤ (if high j i then v i else 0) := by split <;> simp [hv]
      by_cases h : ∃ j, high j i = true
      · obtain ⟨j,hj⟩ := h
        rw [if_pos ⟨j,hj⟩]
        exact ((if_pos hj).symm : v i = if high j i then v i else 0).le.trans
          (Finset.single_le_sum (fun j _ => hTerm j) (Finset.mem_univ j))
      · rw [if_neg h]
        exact Finset.sum_nonneg fun j _ => hTerm j
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => hh j

/-- Centering the original output against its normalized target law
costs at most twice the total variation of the input row. -/
theorem originalAcceptedGraphHigh_center_le {O : Type*} [Fintype O]
    (ideal : O → ℝ) (hIdeal : ∀ o, 0 ≤ ideal o) (hTotal : ∑ o, ideal o = 1) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) Y) ≤ 2 * acceptedL1 Y := by
  let q (o : O) := (ideal o : ℂ)
  let w := ∑ o, Y o
  have hNorm (o : O) : ‖q o‖ = ideal o := by unfold q; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hIdeal o)]
  have hPoint (o : O) : ‖centerAccepted q Y o‖ ≤ ‖Y o‖ + ‖w‖ * ideal o := by
    change ‖Y o-w*q o‖ ≤ _
    rw [← hNorm o,← norm_mul]
    exact norm_sub_le _ _
  unfold acceptedL1
  calc
    _ ≤ ∑ o, (‖Y o‖+‖w‖*ideal o) := Finset.sum_le_sum fun o _ => hPoint o
    _ = (∑ o, ‖Y o‖)+‖w‖ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hTotal,mul_one]
    _ ≤ _ := by linarith only [norm_sum_le Finset.univ Y]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphFullUnion


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationCoinSlots originalRankedJobFiber

private abbrev cvqcPrivate18_Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev cvqcPrivate18_depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev cvqcPrivate18_copies (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate18_Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (cvqcPrivate18_depth lam C)
private abbrev cvqcPrivate18_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private theorem cvqcPrivate18_acceptedL1_normalizedSum_le {I O : Type*} [Fintype I] [Fintype O]
    (Y : I → O → ℂ) (bound : I → ℝ) (h : ∀ i, acceptedL1 (Y i) ≤ bound i) :
    acceptedL1 ((Fintype.card I : ℂ)⁻¹ • ∑ i, Y i) ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, bound i := by
  let c := (Fintype.card I : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  rw [show (Fintype.card I : ℂ)⁻¹ = (c : ℂ) by simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
  simp only [acceptedL1,Pi.smul_apply,Finset.sum_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ o, ∑ i, ‖Y i o‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => h i

private theorem cvqcPrivate18_rosterRawTerms_product {X R O : Type*} [Fintype X] [Fintype R]
    (c : ℝ) (mass : R → ℝ) (row : X → R → O → ℂ) (take : X → R → Prop) [∀ x r, Decidable (take x r)] :
    (∑ i : X × R, if take i.1 i.2 then ((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2 else 0) =
      (c : ℂ) • ∑ x : X, ∑ r : R, if take x r then (mass r : ℂ) • row x r else 0 := by
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : take x r
  · simp only [if_pos h,Complex.ofReal_mul,smul_smul]
  · simp only [if_neg h,smul_zero]

private theorem cvqcPrivate18_rankRaw_comm {K C R Y : Type*} [Fintype K] [Fintype C] [Fintype R]
    [AddCommMonoid Y] [Module ℂ Y] (a b : ℂ) (f : R → K → C → Y) :
    (a • ∑ k, b • ∑ c, ∑ r, f r k c) = ∑ r, a • ∑ k, b • ∑ c, f r k c := by
  simp only [Finset.smul_sum]
  calc
    _ = ∑ k, ∑ r, ∑ c, a • b • f r k c :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Sum the high graph exception of every original preparation job
under the full decoded rank and color law. The hypothesis is the
literal raw-path bound with just the one job's independent ranks
and colors averaged, while all other original private fields stay fixed. -/
theorem originalAcceptedGraphHigh_fullRoster_le {R O : Type*} [Fintype R] [Fintype O]
    (lam : ℕ) (C : TargetCircuit)
    (row : cvqcPrivate18_Roster lam C → R → O → ℂ) (mass : R → ℝ) (hMass : ∀ r, 0 ≤ mass r)
    (hRow : ∀ x r o, row x r o = ((row x r o).re : ℂ) ∧ 0 ≤ (row x r o).re)
    (high : cvqcPrivate18_Jobs lam C → cvqcPrivate18_Roster lam C → R → Bool)
    (bound : (j : cvqcPrivate18_Jobs lam C) → OriginalRankedJobBackground lam C j → ℝ) :
    let term (j : cvqcPrivate18_Jobs lam C) (x : cvqcPrivate18_Roster lam C) (r : R) :=
      if high j x r then (mass r : ℂ) • row x r else 0
    let one (j : cvqcPrivate18_Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ r : R, ((cvqcPrivate18_copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (cvqcPrivate18_copies lam C j)), ((2 : ℂ)^(cvqcPrivate18_copies lam C j))⁻¹ •
          ∑ c : Qubits (cvqcPrivate18_copies lam C j), term j ((originalRankedJobFiber lam C j).symm (bg,k,c)) r
    (∀ j bg, acceptedL1 (one j bg) ≤ bound j bg) →
    let exceptional := (Fintype.card (cvqcPrivate18_Roster lam C) : ℂ)⁻¹ • ∑ x : cvqcPrivate18_Roster lam C, ∑ r : R,
      if ∃ j, high j x r = true then (mass r : ℂ) • row x r else 0
    acceptedL1 exceptional ≤ ∑ j : cvqcPrivate18_Jobs lam C,
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg := by
  intro term one hBound exceptional
  let c := (Fintype.card (cvqcPrivate18_Roster lam C) : ℝ)⁻¹
  let sample := cvqcPrivate18_Roster lam C × R
  let weight (i : sample) := c * mass i.2
  let output (i : sample) := row i.1 i.2
  let event (j : cvqcPrivate18_Jobs lam C) (i : sample) := high j i.1 i.2
  let budget (j : cvqcPrivate18_Jobs lam C) :=
    (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg
  have hWeight (i : sample) : 0 ≤ weight i := mul_nonneg (by unfold c; positivity) (hMass i.2)
  have hJob (j : cvqcPrivate18_Jobs lam C) :
      acceptedL1 (∑ i : sample, if event j i then (weight i : ℂ) • output i else 0) ≤ budget j := by
    have hProd := cvqcPrivate18_rosterRawTerms_product c mass row (fun x r => high j x r = true)
    change acceptedL1 (∑ i : sample, if high j i.1 i.2 then ((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2 else 0) ≤ _
    rw [hProd,show (c : ℂ) = (Fintype.card (cvqcPrivate18_Roster lam C) : ℂ)⁻¹ by simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
    change acceptedL1 ((Fintype.card (cvqcPrivate18_Roster lam C) : ℂ)⁻¹ • ∑ x : cvqcPrivate18_Roster lam C, ∑ r : R, term j x r) ≤ _
    have hAverage := originalRankedJobFiber_average lam C j (fun x => ∑ r : R, term j x r)
    have hOne (bg : OriginalRankedJobBackground lam C j) :
        ((cvqcPrivate18_copies lam C j).factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin (cvqcPrivate18_copies lam C j)),
          ((2 : ℂ)^(cvqcPrivate18_copies lam C j))⁻¹ • ∑ c : Qubits (cvqcPrivate18_copies lam C j), ∑ r : R,
            term j ((originalRankedJobFiber lam C j).symm (bg,k,c)) r = one j bg :=
      cvqcPrivate18_rankRaw_comm _ _ _
    simp only [hOne] at hAverage
    exact (congrArg acceptedL1 hAverage).le.trans (cvqcPrivate18_acceptedL1_normalizedSum_le (one j) (bound j) (hBound j))
  have h := originalAcceptedGraphHigh_union_le output weight hWeight (fun i => hRow i.1 i.2) event budget hJob
  let take (x : cvqcPrivate18_Roster lam C) (r : R) : Prop := ∃ j, high j x r = true
  let choose (x : cvqcPrivate18_Roster lam C) (r : R) : Decidable (take x r) := by
    unfold take
    exact Fintype.decidableExistsFintype
  change acceptedL1 (∑ i : sample, @ite (O → ℂ) (take i.1 i.2) (choose i.1 i.2)
    (((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2) 0) ≤ _ at h
  rw [@cvqcPrivate18_rosterRawTerms_product _ _ _ _ _ c mass row take choose] at h
  have hSelect : (∑ x : cvqcPrivate18_Roster lam C, ∑ r : R,
      @ite (O → ℂ) (take x r) (choose x r) ((mass r : ℂ) • row x r) 0) =
      ∑ x : cvqcPrivate18_Roster lam C, ∑ r : R, @ite (O → ℂ) (∃ j, high j x r = true)
        (Nat.decidableExistsFin (fun j => high j x r = true)) ((mass r : ℂ) • row x r) 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases ht : ∃ j, high j x r = true
    · have ht' : take x r := ht
      simp only [if_pos ht,if_pos ht']
    · have ht' : ¬ take x r := ht
      simp only [if_neg ht,if_neg ht']
  have hTransport := (congrArg (fun sum : O → ℂ => acceptedL1 ((c : ℂ) • sum)) hSelect).symm.le.trans h
  simpa only [exceptional,c,Complex.ofReal_inv,Complex.ofReal_natCast] using hTransport

/-- The exact ranked preparation bound at the original strict cutoff
is within the exponential factor used in the final resource error. -/
theorem originalRankedGraphHigh_exponential (cutoff : ℕ) :
    (3/4 : ℝ)^(cutoff+1) ≤ Real.exp (-(cutoff : ℝ)/16) := by
  have hBase : (3/4 : ℝ) ≤ Real.exp (-(1/4)) := by
    linarith [Real.add_one_le_exp (-(1/4 : ℝ))]
  calc
    _ ≤ ((3/4 : ℝ)^cutoff)*1 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (3/4 : ℝ)^cutoff := mul_one _
    _ ≤ Real.exp (-(1/4))^cutoff := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(1/4)*(cutoff : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) cutoff])

end

end QSampVerif.HNTest.NativeMeasurement

end


