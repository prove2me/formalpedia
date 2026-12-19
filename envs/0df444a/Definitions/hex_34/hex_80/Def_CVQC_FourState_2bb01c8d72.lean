-- Prove2me | Definitions.hex_34.hex_80.Def_CVQC_FourState_2bb01c8d72
-- name    : CVQC_FourState_2bb01c8d72
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:21:13.954581+00:00
-- url     : https://prove2.me/theorems/3480b2e1-626b-5e35-a926-5d5c84b0cef3
-- title:
--   Four Original Roster Clean Output
-- statement:
--   - **Four Original Roster Clean Output.** Select a literal accepted readout for each kept key that occurs. This keeps the original continuation when consumed pads vary on accepting histories with the same kept key.
--   - **Four Original Kept Readout Fiber.** Choose one passing measured key tape on the original raw path. The original key equivalence fills every kept-root fiber with the same measured tape, so the literal later readout uses one common choice.
--   - **Four Original Roster Clean Disclosure.** The clean original Four formula also sums over the actual disclosure response. Different original preparation transcripts may be kept in the later effects.
--   - **Four Original Roster Target Output.** The original front-boundary output equals the sum of the actual disclosure paths and the public Four paths on the selected geometry. The final linear continuation reads the original accepted history.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput.lean), [Lem_QSampVerif_ProtocolFourOriginalKeptReadoutFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalKeptReadoutFiber.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterCleanDisclosure](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterCleanDisclosure.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterTargetOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterTargetOutput.lean), [Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput.lean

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

import Definitions.hex_f6.hex_43.Def_CVQC_FourState_2b70cda43e
import Definitions.hex_62.hex_83.Def_CVQC_QuantumCircuits_4b5345d0f2
import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput


set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n
private abbrev cvqcPrivate1_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate1_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate1_Width (jobs : List PreparationTreeKind) (v d k : ℕ) := fourOriginalRosterWidth d (originalRosterWidth jobs v) k

/-- Select a literal accepted readout for each kept key that occurs.
This keeps the original continuation when consumed pads vary on
accepting histories with the same kept key. -/
noncomputable def originalRosterKeptReadout {Raw Leaves Roots A : Type*} [Zero A]
    (root : Leaves → Roots) (passes : Raw → Leaves → Prop) (readout : Raw → Leaves → A) :
    Raw → Roots → A :=
  fun a p => if h : ∃ l, root l = p ∧ passes a l then readout a h.choose else 0

theorem originalRosterKeptReadout_agrees {Raw Leaves Roots A : Type*} [Zero A]
    (root : Leaves → Roots) (passes : Raw → Leaves → Prop) (readout : Raw → Leaves → A)
    (hReadout : ∀ a l l', passes a l → passes a l' → root l = root l' → readout a l = readout a l')
    (a : Raw) (l : Leaves) (hPass : passes a l) :
    readout a l = originalRosterKeptReadout root passes readout a (root l) := by
  have h : ∃ p, root p = root l ∧ passes a p := ⟨l,rfl,hPass⟩
  rw [originalRosterKeptReadout,dif_pos h]
  exact hReadout a l h.choose hPass h.choose_spec.2 h.choose_spec.1.symm

/-- The coefficient of an original public Four path is determined
by its clipped raw widths and the clear Four roster. -/
noncomputable def originalRosterAcceptedPathWeight {n : ℕ} {v d : ℕ} {jobs : List PreparationTreeKind}
    {pattern : ∀ j : cvqcPrivate1_FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool}
    {V : ∀ j : cvqcPrivate1_FourJobs jobs, AddSubgroup (cvqcPrivate1_Word (originalRosterWidth jobs v j))}
    {s : cvqcPrivate1_FourJobs jobs → ℂ} (cap : ℕ)
    (path : NativePacketReadPath n (fun k => 3*cvqcPrivate1_Width jobs v d k))
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0)
    (q : ∀ i : Fin (cvqcPrivate1_Cuts jobs d), cvqcPrivate1_Key (3*cvqcPrivate1_Width jobs v d i.val)) : ℝ :=
  fourOriginalRosterAcceptedClearWeight
    (fun k => decide (3*cvqcPrivate1_Width jobs v d k ≤ ((List.ofFn (path.raw k)).take cap).length)) F q

/-- A public Four window on the original prover paths transforms the
uniform entering leaf-key average into an exact clean root-key average.
Every path's weight is charged to the same input reference, and the
later original readout may retain its full raw path and kept keys. -/
theorem originalRosterPublicPaths_leafAverage_cleanOutput {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    {jobs : List PreparationTreeKind} {v d : ℕ}
    (pattern : ∀ j : cvqcPrivate1_FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool)
    (V : ∀ j : cvqcPrivate1_FourJobs jobs, AddSubgroup (cvqcPrivate1_Word (originalRosterWidth jobs v j)))
    (s : cvqcPrivate1_FourJobs jobs → ℂ) (hScale : ∀ j, s j ≠ 0)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (past : Transcript)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (originalRosterWidth jobs v) 0 × S) ℂ)
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0) (aux : S → ℂ)
    (fault : cvqcPrivate1_FourJobs jobs → Fin (4^d) → Bool) (hSupport : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let width := originalRosterWidth jobs v
    let N := cvqcPrivate1_Cuts jobs d
    let m k := 3*cvqcPrivate1_Width jobs v d k
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate1_Key (m i.val)
    let Roots := ∀ j, cvqcPrivate1_Key (width j)
    let Leaves := ∀ j, Fin (4^d) → cvqcPrivate1_Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let path (a : Raw) := originalRosterReadPath P next start cap past a V
    let tape (p : Leaves) := fourOriginalRosterMeasuredEquiv width (book p).2
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (a : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a).step (path a).msg (path a).raw
      (path a).select G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    ∀ (readout : Raw → Leaves → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A)
      (keptReadout : Raw → Roots → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A),
      (∀ a p, (path a).passes 0 N (tape p) → readout a p = keptReadout a (book p).1) →
      let weight (a : Raw) (q : Q) := originalRosterAcceptedPathWeight cap (path a) F q
      (∀ a q, 0 ≤ weight a q ∧ weight a q ≤ F.weight) ∧
        ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : Raw, readout a p
          (nativePacketPhysicalSuffix m (path a).step (path a).msg (path a).raw (path a).select (path a).accept 0 N
            (tape p) (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux)))) =
          ∑ a : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a q : ℂ) •
            keptReadout a root (amplitudeDensity (outer a q *ᵥ clearRoot root)))) ∧
        (∑ a : Raw, ∑ q : Q, weight a q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro width N m Raw Q Roots Leaves book path tape clearRoot outer readout keptReadout hFreeze weight
  let ready (a : Raw) (k : ℕ) := decide (m k ≤ ((List.ofFn ((path a).raw k)).take cap).length)
  let input (p : Leaves) := G *ᵥ F.padded (fun j l => p j l.val) aux
  let density (a : Raw) (p : Leaves) := nativePacketPhysicalSuffix m (path a).step (path a).msg (path a).raw
    (path a).select (path a).accept 0 N (tape p) (amplitudeDensity (input p))
  have hOne (a : Raw) := nativeFourOriginalRosterLeafAverage_cleanDensity aux hScale
    (path a).step (path a).msg (path a).raw (path a).select (ready a) G F fault hSupport hLow hUnit (keptReadout a)
  have hWeight (a : Raw) : ∀ q, 0 ≤ weight a q ∧ weight a q ≤ F.weight := (hOne a).1
  have hExact (a : Raw) := (hOne a).2
  have hRow (a : Raw) :
      (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, keptReadout a (book p).1 (density a p)) =
        (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a q : ℂ) •
          keptReadout a root (amplitudeDensity (outer a q *ᵥ clearRoot root))) := hExact a
  refine ⟨hWeight,?_,?_⟩
  · change ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : Raw, readout a p (density a p))) = _
    rw [Finset.sum_comm,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← hRow a]
    apply congrArg ((Fintype.card Leaves : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact (path a).physicalSuffix_readout_congr 0 N (tape p) (input p) (readout a p) (keptReadout a (book p).1)
      (hFreeze a p)
  · let step k := nativePacketProverStep P (start+k)
    let E := nativePacketProverPathArray P start N
    let Rows := ∀ i : Fin N, Qubits (step i.val).outW.length
    let select k (_ : Transcript) (r : Qubits (step k).outW.length) :=
      originalRosterReplyWord (cvqcPrivate1_Width jobs v d k) ((List.ofFn r).take cap)
    let tableOuter (raw : Rows) (q : Q) :=
      let tr := nativePacketTranscriptFromRows step next past (fourOriginalRosterRawRow raw)
      (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
        (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    have hOuter (a : Raw) (q : Q) : outer a q = tableOuter (E a) q := by
      let K (raw : ∀ k, Qubits (step k).outW.length) :=
        (fourOriginalRosterFramedHistory step (fun k => next (nativePacketTranscriptFromRows step next past raw k))
          raw (fun k => select k past) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      exact congrArg K (originalRosterReadPath_rawRows P next start cap past a V)
    let μ (raw : Rows) := ∑ q : Q, weight (E.symm raw) q *
      ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (tableOuter raw q *ᵥ clearRoot root))
    calc
      _ = ∑ a : Raw, μ (E a) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun q _ => ?_))
        simp only [Equiv.symm_apply_apply,hOuter]
      _ = ∑ raw : Rows, μ raw := Equiv.sum_comp E μ
      _ ≤ _ := nativeFourOriginalRosterCleanMass_le aux step next past select G F hUnit
        (fun r q => weight (E.symm r) q) (fun r q => (hWeight (E.symm r) q).2)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptReadoutFiber


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms.Complexity HonestSourceEval Distillation
open scoped Classical

/-- Choose one passing measured key tape on the original raw path.
The original key equivalence fills every kept-root fiber with the same
measured tape, so the literal later readout uses one common choice. -/
theorem originalRosterKeptReadout_measuredFiber {Raw Leaves Roots Measured A : Type*} [Zero A]
    (book : Leaves ≃ Roots × Measured) (passes : Raw → Measured → Prop) (readout : Raw → Leaves → A)
    (hReadout : ∀ a l l', passes a (book l).2 → passes a (book l').2 →
      (book l).1 = (book l').1 → readout a l = readout a l')
    (a : Raw) (root : Roots) :
    originalRosterKeptReadout (fun l => (book l).1) (fun a l => passes a (book l).2) readout a root =
      if h : ∃ m, passes a m then readout a (book.symm (root,h.choose)) else 0 := by
  split
  next h =>
    let l := book.symm (root,h.choose)
    have hPair : book l = (root,h.choose) := book.apply_symm_apply _
    have hPass : passes a (book l).2 := (congrArg Prod.snd hPair).symm ▸ h.choose_spec
    have hRoot : (book l).1 = root := congrArg Prod.fst hPair
    have hAgree := originalRosterKeptReadout_agrees (fun l => (book l).1)
      (fun a l => passes a (book l).2) readout hReadout a l hPass
    rw [hRoot] at hAgree
    exact hAgree.symm
  next h =>
    have hNone : ¬∃ l, (book l).1 = root ∧ passes a (book l).2 := by
      rintro ⟨l,_,hPass⟩
      exact h ⟨(book l).2,hPass⟩
    rw [originalRosterKeptReadout,dif_neg hNone]

/-- Re-expressing the same original recorded book at a common private
suffix preserves every selected wire and decoded retained pad. -/
theorem originalRoster_eq_of_recordedData {v d bits base ambient source source' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient source gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' jobs tapes' keys')
    (hSource : source = source') (hPerm : π = π') (hTapes : tapes = tapes') (hKeys : keys = keys') :
    L.originalWirePlacement = R.originalWirePlacement ∧ L.originalLeafPads = R.originalLeafPads ∧
      L.originalJobSecret = R.originalJobSecret ∧ L.originalRosterKeyTape = R.originalRosterKeyTape := by
  subst source'
  subst π'
  subst tapes'
  subst keys'
  cases L
  cases R
  exact ⟨rfl,rfl,rfl,rfl⟩

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanDisclosure


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Key (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n
private abbrev cvqcPrivate3_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The clean original Four formula also sums over the actual disclosure
response. Different original preparation transcripts may be kept in the
later effects. The disclosure and public Four paths spend one entering
reference across all those outcomes. -/
theorem originalRosterDisclosurePaths_leafAverage_cleanOutput {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    {jobs : List PreparationTreeKind} {v d : ℕ}
    (pattern : ∀ j : cvqcPrivate3_FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool)
    (V : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v j)))
    (s : cvqcPrivate3_FourJobs jobs → ℂ) (hScale : ∀ j, s j ≠ 0)
    (P : Prover) (next : Transcript → Str) (cut cap : ℕ) (history : Transcript) (disclosure : Str)
    (hNext : ∀ u w : Transcript, u.length = w.length → next u = next w)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (originalRosterWidth jobs v) 0 × S) ℂ)
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0) (aux : S → ℂ)
    (fault : cvqcPrivate3_FourJobs jobs → Fin (4^d) → Bool) (hSupport : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let width := originalRosterWidth jobs v
    let N := cvqcPrivate3_Cuts jobs d
    let start := cut+1
    let m k := 3*fourOriginalRosterWidth d width k
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate3_Key (m i.val)
    let Roots := ∀ j, cvqcPrivate3_Key (width j)
    let Leaves := ∀ j, Fin (4^d) → cvqcPrivate3_Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history
    let path (a : D) (b : Raw) := originalRosterReadPath P next start cap (past a) b V
    let tape (p : Leaves) := fourOriginalRosterMeasuredEquiv width (book p).2
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (a : D) (b : Raw) (q : Q) :=
      (fourOriginalRosterFramedHistory (path a b).step (path a b).msg (path a b).raw (path a b).select
        (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    ∀ (actualPast : D → Leaves → Transcript)
      (readout : D → Raw → Leaves → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A),
      (∀ a p, (actualPast a p).length = (past a).length) →
      (∀ a b p p', (path a b).passes 0 N (tape p) → (path a b).passes 0 N (tape p') →
        (book p).1 = (book p').1 → readout a b p = readout a b p') →
      let keptReadout (a : D) := originalRosterKeptReadout (fun p : Leaves => (book p).1)
        (fun b p => (path a b).passes 0 N (tape p)) (readout a)
      let weight (a : D) (b : Raw) (q : Q) := originalRosterAcceptedPathWeight cap (path a b) F q
      (∀ a b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight) ∧
        ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : D, ∑ b : Raw,
          let packet := originalRosterReadPath P next start cap (actualPast a p) b V
          readout a b p (nativePacketPhysicalSuffix m packet.step packet.msg packet.raw packet.select packet.accept 0 N
            (tape p) (amplitudeDensity (A₁ a *ᵥ (G *ᵥ F.padded (fun j l => p j l.val) aux))))) =
          ∑ a : D, ∑ b : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a b q : ℂ) •
            keptReadout a b root (amplitudeDensity (outer a b q *ᵥ clearRoot root)))) ∧
        (∑ a : D, ∑ b : Raw, ∑ q : Q, weight a b q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a b q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro width N start m D Raw Q Roots Leaves book A₁ past path tape clearRoot outer actualPast readout hLen hPair keptReadout weight
  have hOne (a : D) := originalRosterPublicPaths_leafAverage_cleanOutput pattern V s hScale
    P next start cap (past a) (A₁ a * G) F aux fault hSupport hLow hUnit (readout a) (keptReadout a)
    (fun b p => originalRosterKeptReadout_agrees _ _ _ (hPair a) b p)
  have hWeight (a : D) : ∀ b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight := (hOne a).1
  have hExact (a : D) := (hOne a).2.1
  have hMass (a : D) := (hOne a).2.2
  refine ⟨hWeight,?_,?_⟩
  · let density (a : D) (b : Raw) (p : Leaves) (Qpath : NativePacketReadPath P.n m) :=
      readout a b p (nativePacketPhysicalSuffix m Qpath.step Qpath.msg Qpath.raw Qpath.select Qpath.accept 0 N
        (tape p) (amplitudeDensity (A₁ a *ᵥ (G *ᵥ F.padded (fun j l => p j l.val) aux))))
    have hPacket (a : D) (b : Raw) (p : Leaves) :
        originalRosterReadPath P next start cap (actualPast a p) b V = path a b :=
      originalRosterReadPath_eq_of_length P next next start cap (actualPast a p) (past a) b V (hLen a p) hNext
    change (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : D, ∑ b : Raw,
      density a b p (originalRosterReadPath P next start cap (actualPast a p) b V)) = _
    rw [Finset.sum_comm,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hPacket,density,Matrix.mulVec_mulVec]
    exact hExact a
  · let Ω := liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)
    calc
      _ ≤ ∑ a : D, F.weight * refMass Ω (A₁ a * G) := Finset.sum_le_sum (fun a _ => hMass a)
      _ = _ := by rw [← Finset.mul_sum,adaptiveDisclosure_refMass P (fun _ => disclosure) cut history Ω G]

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterTargetOutput


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding CCZInjection
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate4_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original front-boundary output equals the sum of the actual
disclosure paths and the public Four paths on the selected geometry.
The final linear continuation reads the original accepted history. -/
theorem originalRosterTargetOutput_eq_public {O : Type*} [Fintype O] [DecidableEq O]
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    {front beforeCCZ prior V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R' : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript) (P : Prover)
    (decode : Str → Option O) (ψ : QState P.n)
    (css : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate4_FourJobs jobs) (y : Fin 3 → cvqcPrivate4_Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hSelection : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate4_Cuts jobs d
    let endFour := start+N
    let endDecoration := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    let fixedNext := R'.originalRosterPublicNext start
    let readout := nativeAcceptedOutput P next output endFour (V.rounds x-endFour)
    history.length = cut →
    (front.output (front.view x tape history)).isSome = true →
    cut ≤ prior.rounds x → endFour ≤ V.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    endDecoration = start+protocolFourAndGadgetRounds lam C →
    beforeCCZ.msgBound x = V.msgBound x →
    (∀ tr, tr.length < endDecoration → V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr)) →
    (∀ tr, tr.take cut = history →
      context (beforeCCZ.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ beforeCCZ.msgBound x →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (τ.take endDecoration))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape cut history decode (amplitudeDensity ψ) =
      ∑ a : Path P cut 1, ∑ b : Path P start N,
        let past := adaptiveResourceHistory P next cut 1 a history
        let A := adaptivePathKraus P next cut 1 a history
        let tr := adaptiveResourceHistory P fixedNext start N b past
        let Q := originalRosterReadPath P fixedNext start (beforeCCZ.msgBound x) past b css
        readout tr (nativePacketPhysicalSuffix (fun k => 3*fourOriginalRosterWidth d (originalRosterWidth jobs v) k)
          Q.step Q.msg Q.raw Q.select Q.accept 0 N
          (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2)
          (amplitudeDensity (A *ᵥ ψ))) := by
  intro x cut start N endFour endDecoration next output fixedNext readout
    hHistory hFront hPrior hFour hFinal hDecoration hCap hNext hContext hBounds hSize hFrontPass hDecorationPass hPriorPass
  have hCount : rounds jobs d = N := originalRosterCount jobs d
  let pass (tr : Transcript) := ∀ r : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr r.val = true
  let admit (tr : Transcript) := decide (pass tr)
  have hTake (tr : Transcript) (h : history <+: tr) : tr.take cut = history := by
    obtain ⟨tail,rfl⟩ := h
    exact (congrArg (fun n => (history++tail).take n) hHistory.symm).trans List.take_append_length
  have hFullPrefix (a : Path P cut 1) (b : Path P start N) :
      history <+: adaptiveResourceHistory P next start N b (adaptiveResourceHistory P next cut 1 a history) := by
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hReject (a : Path P cut 1) (b : Path P start N) :
      let past := adaptiveResourceHistory P next cut 1 a history
      let tr := adaptiveResourceHistory P next start N b past
      admit tr = false → ∀ τ, tr <+: τ → output τ = none := by
    intro past tr hFail τ hPrefix
    have hPost : past.length = start := by rw [adaptiveResourceHistory_length,hHistory]
    have hLen : tr.length = cut+1+rounds jobs d := by
      rw [adaptiveResourceHistory_length,hPost,hCount]
    have hFirst := hTake tr (hFullPrefix a b)
    exact R.literalFourReject_noExtension hCB hState hRoute lam C tape tr decode hClock
      hDecoration hLen (by rwa [hFirst]) hCap
      (fun u hu => hContext u (hTake u ((hFullPrefix a b).trans hu))) hDecorationPass
      (of_decide_eq_false hFail) τ hPrefix
  rw [protocolNativeTargetCutOutput_fourSplit front prior V P lam C tape history N decode (amplitudeDensity ψ)
    admit hHistory hPrior hFour hFinal hFrontPass hPriorPass hReject]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  let past := adaptiveResourceHistory P next cut 1 a history
  let A := adaptivePathKraus P next cut 1 a history
  let tr := adaptiveResourceHistory P next start N b past
  let B := adaptivePathKraus P next start N b past
  let Q := originalRosterReadPath P fixedNext start (beforeCCZ.msgBound x) past b css
  have hLenPast : past.length = start := by rw [adaptiveResourceHistory_length,hHistory]
  have hPast : past.take cut = history := hTake _ (List.prefix_append _ _)
  have hContext' (u : Transcript) (hu : u.take start = past) :
      context (beforeCCZ.view x tape u) = contextWord v d bits base sourceRounds π jobs tapes keys := by
    apply hContext
    have he : (u.take start).take cut = u.take cut := by rw [List.take_take,Nat.min_eq_left (Nat.le_succ cut)]
    rw [← he,hu,hPast]
  have hCommands (u : Transcript) (_ : start ≤ u.length) (hu : u.length < start+N) :
      next u = (beforeCCZ.next (beforeCCZ.view x tape u)).take (beforeCCZ.msgBound x) := by
    have hLe : start+N ≤ endDecoration := by
      rw [hDecoration,← hCount,hClock]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    unfold next
    rw [hNext u (hu.trans_le hLe),hCap]
  have hAccept : (∀ i : Fin N, R.literalVerdicts (front := front) (V := beforeCCZ) x tr i.val = true) ↔ pass tr := by
    constructor
    · intro h r
      have he := h ⟨r.val,hCount ▸ r.isLt⟩
      simpa only [literalVerdicts,hCap] using he
    · intro h i
      have he := h ⟨i.val,hCount.symm ▸ i.isLt⟩
      simpa only [literalVerdicts,hCap] using he
  have hDyad (K : Matrix (Qubits P.n) (Qubits P.n) ℂ) (w : QState P.n) :
      K * amplitudeDensity w * Kᴴ = amplitudeDensity (K *ᵥ w) := physicalConjugation_dyad K w w
  change readout tr (if admit tr then B * (A * amplitudeDensity ψ * Aᴴ) * Bᴴ else 0) = _
  rw [hDyad A,hDyad B]
  have hPath := R.originalRosterReadPath_apply_public R' hCB hState hRoute lam C tape past P b css hCSS
    hSelection hClock (A *ᵥ ψ) next readout hLenPast (by rwa [hPast]) hContext' hCommands hBounds hSize
  change readout (adaptiveResourceHistory P fixedNext start N b past)
    (nativePacketPhysicalSuffix _ Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity (A *ᵥ ψ))) =
    readout tr (if ∀ i : Fin N, R.literalVerdicts (front := front) (V := beforeCCZ) x tr i.val = true
      then amplitudeDensity (B *ᵥ (A *ᵥ ψ)) else 0) at hPath
  rw [if_congr hAccept rfl rfl] at hPath
  simpa only [admit,decide_eq_true_eq] using hPath.symm

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding CCZInjection
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Key (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate5_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate5_Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : cvqcPrivate5_FourJobs jobs, Fin (4^d) → cvqcPrivate5_Key (originalRosterWidth jobs v j)

/-- The literal paired readout agrees on passing public Four paths
with the same retained keys. -/
noncomputable def OriginalRosterTargetPassingReadout {O : Type*}
    [Fintype O] [DecidableEq O]
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ Vfy : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : cvqcPrivate5_Leaves jobs v d → Str) (history : cvqcPrivate5_Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (originalRosterWidth jobs v j)))
    (pub : Transcript → Str) : Prop :=
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate5_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate5_Cuts jobs d
    let endFour := start+N
    let Leaf := cvqcPrivate5_Leaves jobs v d
    let D := Path P cut 1
    let Raw := Path P start N
    let book := fourOriginalRosterKeyEquiv d width pattern
    let history₀ := history (fun _ _ => 0)
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
    let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
    let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
    let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
      (Vfy.rounds x-endFour) (after a b p)
    let path (a : D) (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let pad (p : Leaf) := fourOriginalRosterMeasuredEquiv width (book p).2
    ∀ a b p p', (path a b).passes 0 N (pad p) → (path a b).passes 0 N (pad p') →
      (book p).1 = (book p').1 → readout a b p = readout a b p'

/-- The original guarded leaf-pad average after the public Four path,
with the literal retained output and its common reference-mass bound. -/
noncomputable def OriginalRosterTargetLeafAverageResult {S O : Type*}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ prior Vfy : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : cvqcPrivate5_Leaves jobs v d → Str) (history : cvqcPrivate5_Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (originalRosterWidth jobs v j))) (s : cvqcPrivate5_FourJobs jobs → ℂ)
    (pub : Transcript → Str) : Prop :=
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate5_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate5_Cuts jobs d
    let endFour := start+N
    let m k := 3*fourOriginalRosterWidth d width k
    let Leaf := cvqcPrivate5_Leaves jobs v d
    let Roots := ∀ j, cvqcPrivate5_Key (width j)
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate5_Key (m i.val)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let history₀ := history (fun _ _ => 0)
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
    let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history₀
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
    let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
    let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
    let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
      (Vfy.rounds x-endFour) (after a b p)
    let path (a : D) (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let keptReadout (a : D) (b : Raw) (root : Roots) :=
      let pass := ∃ measured, (path a b).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
      @dite _ pass (Classical.propDecidable pass) (fun h => readout a b (book.symm (root,h.choose))) (fun _ => 0)
    ∀ (G : Matrix (Qubits P.n) (FourOriginalRosterWords d width 0 × S) ℂ)
      (F : FourOriginalRosterClear d width pattern V s 0) (aux : S → ℂ)
      (fault : cvqcPrivate5_FourJobs jobs → Fin (4^d) → Bool),
      (∀ j, (F j).SupportBound (fault j)) →
      (∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d) →
      (∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) →
      let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
      let outer (a : D) (b : Raw) (q : Q) :=
        (fourOriginalRosterFramedHistory (path a b).step (path a b).msg (path a b).raw (path a b).select
          (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      let weight (a : D) (b : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path a b) F q
      (∀ a b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight) ∧
        ((Fintype.card Leaf : ℂ)⁻¹ • (∑ p : Leaf,
          protocolNativeTargetCutOutput front prior Vfy P lam C (tape p) cut (history p) decode
            (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux))) =
          ∑ a : D, ∑ b : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a b q : ℂ) •
            keptReadout a b root (amplitudeDensity (outer a b q *ᵥ clearRoot root)))) ∧
        (∑ a : D, ∑ b : Raw, ∑ q : Q, weight a b q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a b q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G

/-- The actual linear target continuation of a positive original
Four input can average all independent selected leaf pads before later
stages. On accepted paired prefixes it needs only the equality of the
two literal later effects at equal kept keys. -/
theorem originalRosterTargetOutput_leafAverage_clean {S O : Type*}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π π₀ : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes₀ keys₀ : List Str}
    {front beforeCCZ prior Vfy : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (P : Prover) (keys : cvqcPrivate5_Leaves jobs v d → List Str)
    (roster : ∀ p, FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes (keys p))
    (reference : FourRosterReplay v d bits base ambient sourceRounds gates reports π₀ jobs tapes₀ keys₀)
    (hKeys : ∀ p, (roster p).originalRosterLeafPads = p)
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : cvqcPrivate5_Leaves jobs v d → Str) (history : cvqcPrivate5_Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (originalRosterWidth jobs v j))) (s : cvqcPrivate5_FourJobs jobs → ℂ)
    (hScale : ∀ j, s j ≠ 0)
    (hCSS : ∀ (p : cvqcPrivate5_Leaves jobs v d) (j : cvqcPrivate5_FourJobs jobs) (y : Fin 3 → cvqcPrivate5_Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] ((roster p).originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hSelection : ∀ p (r : Fin (rounds jobs d)), ((roster p).leaves r).selected = (reference.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate5_Cuts jobs d
    let endFour := start+N
    let endDecoration := beforeCCZ.rounds x
    let Leaf := cvqcPrivate5_Leaves jobs v d
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let pub := reference.originalRosterPublicNext start
    (∀ p, (history p).length = cut) →
    (∀ p, (front.output (front.view x (tape p) (history p))).isSome = true) →
    (∀ p, next p (history p) = disclosure) →
    cut ≤ prior.rounds x → endFour ≤ Vfy.rounds x →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    endDecoration = start+protocolFourAndGadgetRounds lam C →
    beforeCCZ.msgBound x = Vfy.msgBound x →
    (∀ p tr, tr.length < endDecoration →
      Vfy.next (Vfy.view x (tape p) tr) = beforeCCZ.next (beforeCCZ.view x (tape p) tr)) →
    (∀ p tr, tr.take cut = history p →
      context (beforeCCZ.view x (tape p) tr) = contextWord v d bits base sourceRounds π jobs tapes (keys p)) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ beforeCCZ.msgBound x →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (front.output (front.view x (tape p) (τ.take cut))).isSome = true) →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x (tape p) (τ.take endDecoration))).isSome = true) →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (prior.output (prior.view x (tape p) (τ.take (prior.rounds x)))).isSome = true) →
    OriginalRosterTargetPassingReadout (v := v) (d := d) (jobs := jobs) P front beforeCCZ Vfy lam C
      tape history disclosure decode V pub →
    OriginalRosterTargetLeafAverageResult (S := S) (v := v) (d := d) (jobs := jobs) P front beforeCCZ prior Vfy lam C
      tape history disclosure decode V s pub := by
  intro x cut start N endFour endDecoration Leaf next pub hLength hFront hReveal hPrior hFour hTarget hDecoration hCap hNext hContext hBounds hSize
    hFrontPass hDecorationPass hPriorPass hPair
  unfold OriginalRosterTargetLeafAverageResult
  dsimp only
  intro G F aux fault hSupport hLow hUnit
  let width := originalRosterWidth jobs v
  let pattern (j : cvqcPrivate5_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
  let D := Path P cut 1
  let Raw := Path P start N
  let book := fourOriginalRosterKeyEquiv d width pattern
  let history₀ := history (fun _ _ => 0)
  let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
  let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
  let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
  let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
  let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
    (Vfy.rounds x-endFour) (after a b p)
  let m k := 3*fourOriginalRosterWidth d width k
  let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history₀
  have hLen (a : D) (p : Leaf) : (actualPast a p).length = (past a).length := by
    simp only [actualPast,past,adaptiveResourceHistory_length,hLength,history₀]
  have hPub (u w : Transcript) (h : u.length = w.length) : pub u = pub w := by
    simp only [pub,originalRosterPublicNext,h]
  obtain ⟨hWeight,hFormula,hMass⟩ := originalRosterDisclosurePaths_leafAverage_cleanOutput
    pattern V s hScale P pub cut (beforeCCZ.msgBound x) history₀ disclosure hPub
    G F aux fault hSupport hLow hUnit actualPast readout hLen hPair
  refine ⟨hWeight,?_,hMass⟩
  refine (congrArg ((Fintype.card Leaf : ℂ)⁻¹ • ·) (Finset.sum_congr rfl (fun p _ => ?_))).trans (hFormula.trans ?_)
  · let ψ := G *ᵥ F.padded (fun j l => p j l.val) aux
    have hPoint := (roster p).originalRosterTargetOutput_eq_public reference hCB hState hRoute lam C (tape p)
      (history p) P decode ψ V (hCSS p) (hSelection p) hClock
        (hLength p) (hFront p) hPrior hFour hTarget hDecoration hCap (hNext p) (hContext p) hBounds hSize
        (hFrontPass p) (hDecorationPass p) (hPriorPass p)
    rw [hPoint]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hKraus : adaptivePathKraus P (next p) cut 1 a (history p) = A₁ a := by
      have hd := (adaptiveDisclosure_eq_of_message P (next p) (fun _ => disclosure) cut (history p) a (hReveal p)).2
      have he : adaptivePathKraus P (fun _ => disclosure) cut 1 a (history p) = A₁ a := by
        obtain ⟨raw,tail⟩ := a
        rfl
      exact hd.trans he
    have hTape : (roster p).originalRosterKeyTape = book p :=
      congrArg (fourOriginalRosterKeyEquiv d width pattern) (hKeys p)
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (actualPast a p) b V
    change readout a b p (nativePacketPhysicalSuffix m packet.step packet.msg packet.raw packet.select packet.accept 0 N
      (fourOriginalRosterMeasuredEquiv width (roster p).originalRosterKeyTape.2)
      (amplitudeDensity (adaptivePathKraus P (next p) cut 1 a (history p) *ᵥ ψ))) = _
    rw [hTape,hKraus]
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    apply congrArg ((Fintype.card (∀ j, cvqcPrivate5_Key (width j)) : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun root _ => Finset.sum_congr rfl (fun q _ => ?_))
    let packet (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let K := (fourOriginalRosterFramedHistory (packet b).step (packet b).msg (packet b).raw (packet b).select
      (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let clear := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let w := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (packet b) F q
    have hKept := originalRosterKeptReadout_measuredFiber book
      (fun b m => (packet b).passes 0 N (fourOriginalRosterMeasuredEquiv width m))
      (readout a) (hPair a) b root
    exact congrArg (fun read => (w : ℂ) • read (amplitudeDensity (K *ᵥ clear))) hKept

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


