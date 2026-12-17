-- Prove2me | Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
-- name    : CVQC_StatePreparation_e71d9faf9f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:36:03.033978+00:00
-- url     : https://prove2.me/theorems/01afe56e-87e7-5da9-8b78-5233a6f78df0
-- title:
--   RSP Tag Round Effect
-- statement:
--   - **RSP Tag Round Effect.** A native circuit reading only an embedded bank tests exactly the reduced ensemble of that bank. The sum traces out all spectator basis coordinates.
--   - **HN Native Retained Layout.** The circuit retains every wire outside the nine data wires and the orientation flag as part of the memory.
--   - **RSP Retained Routing Runtime.** The bound counts the original Bell records followed by three CNOTs for each retained computation wire.
--   - **HN Native Label Layout.** Ten of the clean regular-selector ancillas serve as the fresh output bank and reusable controlled-gate scratch.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPTagRoundEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagRoundEffect.lean), [Lem_QSampVerif_HNNativeRetainedLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeRetainedLayout.lean), [Lem_QSampVerif_RSPRetainedRoutingRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedRoutingRuntime.lean), [Lem_QSampVerif_HNNativeLabelLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeLabelLayout.lean), [Lem_QSampVerif_RSPRetainedDataMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedDataMarginal.lean), [Lem_QSampVerif_HNNativeLabelChannel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeLabelChannel.lean), [Lem_QSampVerif_RSPIdealRoutedComputation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIdealRoutedComputation.lean), [Lem_QSampVerif_HNNativeLabelIdeal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeLabelIdeal.lean), [Lem_QSampVerif_HNNativeClassicalLabel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeClassicalLabel.lean), [Lem_QSampVerif_HNNativePreparationProjector](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativePreparationProjector.lean), [Lem_QSampVerif_HNNativeRetainedDefectFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeRetainedDefectFlag.lean), [Lem_QSampVerif_HNNativeControlledDefectFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeControlledDefectFlag.lean), [Lem_QSampVerif_HNNativeGoodReconstruction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeGoodReconstruction.lean), [Lem_QSampVerif_HNNativePhysicalFailure](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativePhysicalFailure.lean), [Lem_QSampVerif_RSPTagReferenceEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagReferenceEffect.lean), [Lem_QSampVerif_HNNativeSourceDecomposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSourceDecomposition.lean), [Lem_QSampVerif_HNNativeSourceEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSourceEffects.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagRoundEffect.lean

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

import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_90.hex_4d.Def_CVQC_Compiler_51be4d0eb5
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_e5.hex_df.Def_CVQC_StatePreparation_fc0af10d2e
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_da.hex_87.Def_CVQC_StatePreparation_228e430f98


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagRoundEffect


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding IndependentEnsembleHybrid
open BoundedStackExecution Turing E261Clock
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

theorem load_compiler_commutes_data {m n : ℕ} (e : Fin n ↪ Fin m) (program : Layered n)
    (ws : List (Fin m)) (packet : Str) (hDisjoint : ∀ i, xmask ws packet (e i) = false) (ψ : QState m) :
    runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) =
      loadX ws packet (runLayered (Steane.embedCircuit e program) ψ) := by
  funext x
  let mask := xmask ws packet
  let toggle (x : Qubits m) : Qubits m := fun i => xor (x i) (mask i)
  have hData : toggle x ∘ e = x ∘ e := by
    funext i
    change xor (x (e i)) (mask (e i)) = x (e i)
    rw [show mask (e i) = false from hDisjoint i, Bool.xor_false]
  change runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x =
    runLayered (Steane.embedCircuit e program) ψ (toggle x)
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply, hData]
  have hFiber (v : Qubits n) : loadX ws packet ψ (Steane.replaceBits e x v) =
      ψ (Steane.replaceBits e (toggle x) v) := congrArg ψ (replace_xor_mask e x mask hDisjoint v)
  simp only [hFiber]

private theorem cvqcPrivate1_load_compiler_report_mass {m n : ℕ} (e : Fin n ↪ Fin m) (program : Layered n)
    (ports : List (Fin n)) (ws : List (Fin m)) (packet : Str)
    (hDisjoint : ∀ i, xmask ws packet (e i) = false) (ψ : QState m) (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (ports.map (x ∘ e)) then
        ‖runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (ports.map (x ∘ e)) then
        ‖runLayered (Steane.embedCircuit e program) ψ x‖ ^ 2 else 0 := by
  let mask := xmask ws packet
  let toggle (x : Qubits m) : Qubits m := fun i => xor (x i) (mask i)
  have hData (x : Qubits m) : toggle x ∘ e = x ∘ e := by
    funext i
    change xor (x (e i)) (mask (e i)) = x (e i)
    rw [show mask (e i) = false from hDisjoint i, Bool.xor_false]
  have hRun (x : Qubits m) : runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x =
      runLayered (Steane.embedCircuit e program) ψ (toggle x) :=
    congrFun (load_compiler_commutes_data e program ws packet hDisjoint ψ) x
  have hToggle : Function.Involutive toggle := by
    intro x
    funext i
    change xor (xor (x i) (mask i)) (mask i) = x i
    cases x i <;> cases mask i <;> rfl
  let score (x : Qubits m) := if accept (ports.map (x ∘ e)) then
      ‖runLayered (Steane.embedCircuit e program) ψ x‖ ^ 2 else 0
  calc
    _ = ∑ x, score (toggle x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [score, hRun, hData]
    _ = _ := Equiv.sum_comp hToggle.toPerm score

/-- A native circuit reading only an embedded bank tests exactly the reduced
ensemble of that bank. The sum traces out all spectator basis coordinates. -/
theorem nativeRoundEffect_embedded {m n : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (report : List (Fin n)) (accept : Str → Bool) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    let physical : RoundStep m := ⟨[], Steane.embedCircuit e c, report.map e⟩
    let symbolic : RoundStep n := ⟨[], c, report⟩
    (quad (nativeRoundEffect physical [] accept) ψ).re =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        (quad (nativeRoundEffect symbolic [] accept) (fun u => ψ (split.symm (u, s)))).re := by
  let split := wireSubsetBasisEquiv e
  let physical : RoundStep m := ⟨[], Steane.embedCircuit e c, report.map e⟩
  let symbolic : RoundStep n := ⟨[], c, report⟩
  let slice (s : {j : Fin m // j ∉ Set.range e} → Bool) : QState n := fun u => ψ (split.symm (u, s))
  have hLeft : (quad (nativeRoundEffect physical [] accept) ψ).re = ∑ x : Qubits m,
      if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0 := by
    rw [nativeRoundEffect_evaluate, project_summed_reports]
    have hLoad : loadX physical.inW (padEnc []) ψ = ψ := empty_load ψ
    rw [hLoad]
    apply Finset.sum_congr rfl
    intro x _
    change (if accept ((report.map e).map x) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
    rw [List.map_map]
  have hRight (s : {j : Fin m // j ∉ Set.range e} → Bool) :
      (quad (nativeRoundEffect symbolic [] accept) (slice s)).re = ∑ u : Qubits n,
        if accept (report.map u) then ‖runLayered c (slice s) u‖ ^ 2 else 0 := by
    rw [nativeRoundEffect_evaluate, project_summed_reports]
    simp only [symbolic, empty_load]
  change (quad (nativeRoundEffect physical [] accept) ψ).re =
    ∑ s, (quad (nativeRoundEffect symbolic [] accept) (slice s)).re
  rw [hLeft]
  simp_rw [hRight]
  rw [← split.symm.sum_comp (fun x => if accept (report.map (x ∘ e)) then
    ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  let x := split.symm (u, s)
  have hProj : x ∘ e = u := congrArg Prod.fst (split.apply_symm_apply (u, s))
  have hReplace (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact Steane.replaceBits_inside _ _ _ _
    · funext j
      exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => j.2 ⟨k, hk⟩)).trans
        (congrFun (congrArg Prod.snd (split.apply_symm_apply (u, s))) j)
  change (if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
  rw [Steane.runEmbedded_apply, hProj]
  simp only [hReplace, slice]

variable {r : ℕ} [NeZero r] {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

omit [NeZero r] in
/-- An exact compiled tag program tests the same Born mass as its direct
native circuit. The statement also permits appending a routing circuit. -/
theorem TagRoundBounds.effect_eq_compiled (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (c : Layered d.pipeline.data) (reports : List (Fin d.pipeline.data))
    (hG : c.flatten.length ≤ d.pipeline.gates) (hR : reports.length = d.pipeline.reports)
    (hRaw : f (d.header ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports (fullEval c reports) (Nat.le_refl _))
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ)
    (pass : Str → Bool) :
    let A := M.toTM2ComputableAux
    let e := dataWire (d.pipeline.layout A)
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e c, reports.map e⟩
    (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
      (quad (nativeRoundEffect direct [] pass) ψ).re := by
  let A := M.toTM2ComputableAux
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e c, reports.map e⟩
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  have hRead (x : Qubits (d.width A)) : (d.step A).outW.map x = List.ofFn (x ∘ reportWire lay) := by
    change (List.ofFn (reportWire lay)).map x = _
    exact List.map_ofFn
  have hMask (i : Fin d.pipeline.data) : xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false := by
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  change (quad (nativeRoundEffect (d.step A) packet pass) ψ).re = (quad (nativeRoundEffect direct [] pass) ψ).re
  rw [nativeRoundEffect_evaluate, nativeRoundEffect_evaluate, project_summed_reports, project_summed_reports,
    d.step_run A packet hPacket ψ]
  have hLoad : loadX direct.inW (padEnc []) ψ = ψ := empty_load ψ
  rw [hLoad]
  have hDirect (x : Qubits (d.width A)) : direct.outW.map x = reports.map (x ∘ e) := by
    change (reports.map e).map x = _
    rw [List.map_map]
  simp only [hRead, hDirect]
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let φ := loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ
  have hCompiled := W.report_mass d.pipeline.fits p a b hp c reports hG hR hOut φ (d.loaded_ready A w ψ hReady) pass
  change (∑ x : Qubits (d.width A), if pass (List.ofFn (x ∘ reportWire lay)) then
      ‖runLayered (W.circuit d.pipeline.fits p) φ x‖ ^ 2 else 0) =
    ∑ x : Qubits (d.width A), if pass (reports.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0
  rw [hCompiled]
  exact cvqcPrivate1_load_compiler_report_mass e c reports _ _ hMask ψ pass

private theorem cvqcPrivate1_project_word {n : ℕ} (w : List (Fin n)) (a : Qubits w.length) (ψ : QState n) (x : Qubits n) :
    project w a ψ x = if w.map x = List.ofFn a then ψ x else 0 := by
  have hWord : List.ofFn (x ∘ w.get) = w.map x := by
    rw [← List.map_ofFn, show List.ofFn w.get = w from List.ofFn_getElem]
  rw [← hWord]
  unfold project
  apply if_congr _ rfl rfl
  exact ⟨fun h => congrArg List.ofFn (funext h),
    fun h i => congrFun (List.ofFn_injective h) i⟩

omit [NeZero r] in
/-- The projected physical tag round applies the direct native projection
to its quantum data. The packet input, compiler preparation and fixed
reply writing act only on the other coordinates. -/
theorem TagRoundBounds.compiled_reply_state (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (c : Layered d.pipeline.data) (reports : List (Fin d.pipeline.data))
    (hG : c.flatten.length ≤ d.pipeline.gates) (hR : reports.length = d.pipeline.reports)
    (hRaw : f (d.header ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports (fullEval c reports) (Nat.le_refl _))
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let A := M.toTM2ComputableAux
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let w := d.header ++ packet
    let e := dataWire lay
    ∀ (report : Qubits (d.step A).outW.length),
      let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
      let selected : QState (d.width A) := fun y =>
        if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) ψ y else 0
      project (d.step A).outW report (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ)) =
        runLayered (W.preparation d.pipeline.fits p)
          (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) selected) ∘ reportXorBasis lay reply := by
  let A := M.toTM2ComputableAux
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let ws := List.ofFn (d.pipeline.inputWire A)
  let φ := loadX ws (padEnc w) ψ
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  have hMask (i : Fin d.pipeline.data) : xmask ws (padEnc w) (e i) = false := by
    change xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  dsimp only
  intro report
  let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
  let selected : QState (d.width A) := fun y =>
    if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) ψ y else 0
  have hLen : (d.step A).outW.length = d.pipeline.reports := List.length_ofFn
  have hReply : List.ofFn reply = List.ofFn report := (List.ofFn_congr hLen report).symm
  have hRead (x : Qubits (d.width A)) : (d.step A).outW.map x = List.ofFn (x ∘ reportWire lay) := by
    change (List.ofFn (reportWire lay)).map x = _
    exact List.map_ofFn
  have hLoad :
      (fun y => if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) φ y else 0) =
        loadX ws (padEnc w) selected := by
    funext y
    let toggle (i : Fin (d.width A)) := xor (y i) (xmask ws (padEnc w) i)
    have hData : toggle ∘ e = y ∘ e := by
      funext i
      change xor (y (e i)) (xmask ws (padEnc w) (e i)) = y (e i)
      rw [hMask, Bool.xor_false]
    change _ = if reports.map (toggle ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e c) ψ toggle else 0
    rw [hData, show runLayered (Steane.embedCircuit e c) φ =
      loadX ws (padEnc w) (runLayered (Steane.embedCircuit e c) ψ) from
        load_compiler_commutes_data e c ws (padEnc w) hMask ψ]
    rfl
  funext x
  rw [cvqcPrivate1_project_word]
  have hObserved : (d.step A).outW.map x = List.ofFn report ↔ x ∘ reportWire lay = reply := by
    rw [hRead x, ← hReply]
    exact List.ofFn_injective.eq_iff
  have hValue (z : ℂ) : (if (d.step A).outW.map x = List.ofFn report then z else 0) =
      if x ∘ reportWire lay = reply then z else 0 := if_congr hObserved rfl rfl
  rw [hValue, d.step_run A packet hPacket ψ]
  change (if x ∘ reportWire lay = reply then runLayered (W.circuit d.pipeline.fits p) φ x else 0) =
    runLayered (W.preparation d.pipeline.fits p) (loadX ws (padEnc w) selected) (reportXorBasis lay reply x)
  rw [← hLoad]
  exact W.circuit_selected_state d.pipeline.fits p a b hp c reports hG hR hOut φ (d.loaded_ready A w ψ hReady) reply x

/-- The literal final round has the same acceptance effect as direct Bell
measurements on the retained banks, even when their states are arbitrary. -/
theorem TagRoundBounds.effect_eq_direct (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data)
    (hPacket : (rspVerifierTagMessage r log).length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ rspVerifierTagMessage r log).length ≤ d.pipeline.time)
    (hCap : (d.header ++ rspVerifierTagMessage r log).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let A := M.toTM2ComputableAux
    let e := dataWire (d.pipeline.layout A)
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r d.pipeline.data ports
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
    E.circ.flatten.length ≤ d.pipeline.gates →
    f (d.header ++ rspVerifierTagMessage r log) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    (quad (nativeRoundEffect (d.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (quad (nativeRoundEffect direct [] (rspTagReplyAccepted r log)) ψ).re := by
  dsimp only
  intro hG hRaw
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r d.pipeline.data ports
  have hR : E.outW.length = d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).trans d.reportLength.symm
  exact d.effect_eq_compiled M (rspVerifierTagMessage r log) hPacket hTime hCap E.circ E.outW
    hG hR hRaw ψ hReady (rspTagReplyAccepted r log)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeRetainedLayout


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix Kronecker

theorem retainedFlagWire_outsideData (n : ℕ) :
    retainedFlagWire n ∉ Set.range (retainedDataEmbedding n) := by
  rintro ⟨j, hj⟩
  have h := congrArg Fin.val hj
  change j.val + 1 + 1 = 0 at h
  omega

/-- The circuit retains every wire outside the nine data wires and the orientation flag
as part of the memory. -/
abbrev RetainedMemoryWire (n : ℕ) :=
  {i : Fin (regularTagWidth n) // i ∉ Set.range (retainedDataEmbedding n) ∧ i ≠ retainedFlagWire n}

abbrev RetainedMemory (n : ℕ) := RetainedMemoryWire n → Bool

private noncomputable def cvqcPrivate2_assembleRetained {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) : Qubits (regularTagWidth n) := by
  classical
  exact fun i => if hf : i = retainedFlagWire n then p.2.1
    else if hd : i ∈ Set.range (retainedDataEmbedding n) then p.1 (Classical.choose hd)
    else p.2.2 ⟨i, hd, hf⟩

@[simp] private theorem cvqcPrivate2_assembleRetained_data {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (j : Fin 9) :
    cvqcPrivate2_assembleRetained p (retainedDataEmbedding n j) = p.1 j := by
  classical
  have hd : retainedDataEmbedding n j ∈ Set.range (retainedDataEmbedding n) := ⟨j, rfl⟩
  have hf : retainedDataEmbedding n j ≠ retainedFlagWire n :=
    fun h => retainedFlagWire_outsideData n ⟨j, h⟩
  simp [cvqcPrivate2_assembleRetained, hf, hd]

@[simp] private theorem cvqcPrivate2_assembleRetained_flag {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    cvqcPrivate2_assembleRetained p (retainedFlagWire n) = p.2.1 := by
  simp [cvqcPrivate2_assembleRetained]

@[simp] private theorem cvqcPrivate2_assembleRetained_memory {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (i : RetainedMemoryWire n) :
    cvqcPrivate2_assembleRetained p i.val = p.2.2 i := by
  rcases i with ⟨i, hd, hf⟩
  simp [cvqcPrivate2_assembleRetained, hd, hf]

/-- Resolves the physical basis of the retained chart into its three selected registers,
preserving every body, auxiliary and unused tag wire as a memory coordinate. -/
noncomputable def retainedLayoutBasis (n : ℕ) :
    Qubits (regularTagWidth n) ≃ Qubits 9 × (Bool × RetainedMemory n) where
  toFun x := (x ∘ retainedDataEmbedding n, x (retainedFlagWire n), fun i => x i.val)
  invFun := cvqcPrivate2_assembleRetained
  left_inv x := by
    funext i
    by_cases hf : i = retainedFlagWire n
    · subst i
      simp
    by_cases hd : i ∈ Set.range (retainedDataEmbedding n)
    · obtain ⟨j, rfl⟩ := hd
      simp
    · exact cvqcPrivate2_assembleRetained_memory _ ⟨i, hd, hf⟩
  right_inv p := by
    rcases p with ⟨q, b, m⟩
    refine Prod.ext (funext fun j => cvqcPrivate2_assembleRetained_data _ j) (Prod.ext ?_ ?_)
    · exact cvqcPrivate2_assembleRetained_flag _
    · exact funext fun i => cvqcPrivate2_assembleRetained_memory _ i

@[simp] theorem retainedLayoutBasis_symm_data {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (j : Fin 9) :
    (retainedLayoutBasis n).symm p (retainedDataEmbedding n j) = p.1 j :=
  cvqcPrivate2_assembleRetained_data p j

@[simp] theorem retainedLayoutBasis_symm_flag {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    (retainedLayoutBasis n).symm p (retainedFlagWire n) = p.2.1 :=
  cvqcPrivate2_assembleRetained_flag p

@[simp] theorem retainedLayoutBasis_symm_memory {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (i : RetainedMemoryWire n) :
    (retainedLayoutBasis n).symm p i.val = p.2.2 i :=
  cvqcPrivate2_assembleRetained_memory p i

@[simp] theorem retainedLayoutBasis_replaceData {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (r : Qubits 9) :
    Steane.replaceBits (retainedDataEmbedding n) ((retainedLayoutBasis n).symm p) r =
      (retainedLayoutBasis n).symm (r, p.2) := by
  funext i
  by_cases hd : i ∈ Set.range (retainedDataEmbedding n)
  · obtain ⟨j, rfl⟩ := hd
    rw [Steane.replaceBits_inside, retainedLayoutBasis_symm_data]
  · rw [Steane.replaceBits_outside _ _ _ _ hd]
    by_cases hf : i = retainedFlagWire n
    · subst i
      simp
    · exact (retainedLayoutBasis_symm_memory p ⟨i, hd, hf⟩).trans
        (retainedLayoutBasis_symm_memory (r, p.2) ⟨i, hd, hf⟩).symm

/-- The same retained matrix, indexed by its data, flag and memory components. -/
noncomputable def retainedLayoutMatrix {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  ρ.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm

private theorem cvqcPrivate2_dephaseDepolarizedSource_apply {Q M : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
    (ρ : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (x y : Q) (b c : Bool) (m l : M) :
    dephaseDepolarizedSource ρ (x, b, m) (y, c, l) =
      if b = c then
        if x = y then (1 / (Fintype.card Q : ℂ)) * ∑ r : Q, ρ (r, b, m) (r, c, l) else 0
      else 0 := by
  have hI (e : Bool) :
      ((1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M e) =
        Matrix.diagonal (fun p : Q × (Bool × M) => if p.2.1 = e then 1 else 0) := by
    ext ⟨a, d, u⟩ ⟨a', d', u'⟩
    by_cases h : a = a' <;> by_cases h' : d = d' <;> by_cases h'' : u = u' <;>
      simp [flagProjector, h, h', h'']
  unfold dephaseDepolarizedSource
  simp only [hI]
  cases b <;> cases c <;> by_cases h : x = y <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, traceExtracted, h, mul_assoc]

/-- The physically implemented source twirl and flag dephasing agree exactly with
the ideal memory map after indexing the literal retained wires by their roles. -/
theorem nativeDephaseTwirl_eq_ideal {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    retainedLayoutMatrix
        (fairNativeWord (NativePauliTag.bitPhaseWord (retainedFlagWire n))
          (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ)) =
      dephaseDepolarizedSource (retainedLayoutMatrix ρ) := by
  classical
  ext ⟨x, b, m⟩ ⟨y, c, l⟩
  rw [cvqcPrivate2_dephaseDepolarizedSource_apply]
  unfold retainedLayoutMatrix
  rw [Matrix.submatrix_apply, nativeFullTwirl_uniformData_dephasedFlag]
  simp only [retainedLayoutBasis_symm_flag, uniformOnWires, Matrix.of_apply,
    retainedLayoutBasis_replaceData, Matrix.submatrix_apply]
  have hx (q : Qubits 9) (f : Bool) (u : RetainedMemory n) :
      (retainedLayoutBasis n).symm (q, f, u) ∘ retainedDataEmbedding n = q :=
    funext fun i => retainedLayoutBasis_symm_data _ i
  rw [hx x b m, hx y c l]
  norm_num [Qubits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedRoutingRuntime


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic Turing E261Clock
open IndependentEnsembleHybrid

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The bound counts the original Bell records followed by three CNOTs for
each retained computation wire. -/
def routedTagSlots (r : ℕ) : ℕ := 8 * r ^ 2 + 3 * (r * r)

/-- The routed compiler accepts the same six public fields and original
two-field verifier payload as the Bell-only interpreter. The output bank is
the final `r*r` coordinates of its data range. -/
def RoutedTagCompilerCorrect (f : Str → Str) : Prop :=
  ∀ (r : ℕ) [NeZero r] (stride base targetBase : ℕ) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin (targetBase + r * r))
    (output : RSPTagVertex r ↪ Fin (targetBase + r * r)) (hOut : ∀ p v, bank p ≠ output v),
    (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
    (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let width := targetBase + r * r
    f (tagProgramHeader r stride base width (routedTagSlots r) (8 * r ^ 2) ++ rspVerifierTagMessage r log) =
      rawEvalProgram width (routedTagSlots r) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
        (Nat.le_refl _)

theorem routedTagCompiler_exists : ∃ f : Str → Str, PolyTimeComputable f ∧ RoutedTagCompilerCorrect f := by
  obtain ⟨emit, hEmit, he⟩ := rspRoutedTagRawProgram_log_polytime
  choose field hField hf using (fun j : Fin 8 => tupField_polytime j)
  obtain ⟨cut, hCut, hc⟩ : HasProgram (fun a : Fin 2 → ℕ => a 1 - a 0 * a 0) :=
    sub (argument 1) (mul (argument 0) (argument 0))
  let target (w : Str) := cut (tup [field 0 w, field 3 w])
  have hTarget : PolyTimeComputable target := hCut.comp ((hField 0).tup2 (hField 3))
  let payload (w : Str) := tup [field 6 w, field 7 w]
  have hPayload : PolyTimeComputable payload := (hField 6).tup2 (hField 7)
  let pair (w : Str) := tup [field 0 w, field 1 w, field 2 w, field 3 w, target w, payload w]
  have hPair : PolyTimeComputable pair := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, target, payload]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hTarget
    · exact hPayload
  refine ⟨emit ∘ pair, hEmit.comp hPair, ?_⟩
  intro r _ stride base targetBase log hKeep hb hn bank output hOut hBank hOutput
  let width := targetBase + r * r
  let ids := log.retained.reverse.map fun s => unary s.attempt
  let a : Fin 8 → Str := ![unary r, unary stride, unary base, unary width, unary (routedTagSlots r),
    unary (8 * r ^ 2), unary r, tup ids]
  let w := tagProgramHeader r stride base width (routedTagSlots r) (8 * r ^ 2) ++ rspVerifierTagMessage r log
  have hw : w = tup (List.ofFn a) := by
    simp only [w, a, ids, tagProgramHeader, rspVerifierTagMessage,
      List.ofFn_succ, List.ofFn_zero, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hRead (j : Fin 8) : field j w = a j := by rw [hw, hf]
  have hTargetEq : target w = unary targetBase := by
    unfold target
    rw [hRead, hRead]
    have h := hc ![r, width]
    change cut (tup [unary r, unary width]) = unary targetBase
    rw [show cut (tup [unary r, unary width]) = unary (width - r * r) from h, Nat.add_sub_cancel]
  have hPayloadEq : payload w = rspVerifierTagMessage r log := by
    unfold payload
    rw [hRead, hRead]
    rfl
  have hPairEq : pair w = rspRoutedTagCompilerInput r stride base width targetBase (rspVerifierTagMessage r log) := by
    unfold pair rspRoutedTagCompilerInput
    rw [hRead, hRead, hRead, hRead, hTargetEq, hPayloadEq]
    rfl
  dsimp only
  change emit (pair w) = _
  rw [hPairEq]
  exact he r stride base width targetBase log hKeep hb hn bank output hOut hBank hOutput

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

private def cvqcPrivate3_routedHeader (r attempts stride base : ℕ) : Str :=
  tagProgramHeader r stride base (attempts * stride + r * r) (routedTagSlots r) (8 * r ^ 2)

private def cvqcPrivate3_routedInputBound (r attempts stride base : ℕ) : ℕ :=
  (cvqcPrivate3_routedHeader r attempts stride base).length + rspTagPacketBound r attempts

/-- The shared interpreter contains all original attempt banks and the
contiguous chronological output bank. Any continuation scratch is allocated
by extending the prover after this round. -/
def rspRoutedTagBounds (r attempts stride base : ℕ) : TagRoundBounds r :=
  let n := attempts * stride + r * r
  let gates := routedTagSlots r
  let reports := 8 * r ^ 2
  let size := cvqcPrivate3_routedInputBound r attempts stride base
  let time := M.time.eval size
  let cap := size + time * pushMax M.tm.m + (gates * NativeProgramCode.recordWidth n + reports * n)
  ⟨⟨cap, time, n, gates, reports, Nat.le_add_left ..⟩, rspTagPacketBound r attempts, stride, base,
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), rfl⟩

theorem rspRoutedTagBounds_compiler_fits (r attempts stride base : ℕ) (packet : Str)
    (hPacket : packet.length ≤ rspTagPacketBound r attempts) :
    let d := rspRoutedTagBounds M r attempts stride base
    M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
  let d := rspRoutedTagBounds M r attempts stride base
  have hLen : (d.header ++ packet).length ≤ cvqcPrivate3_routedInputBound r attempts stride base := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  refine ⟨evalNat_monotone _ hLen, ?_⟩
  exact (Nat.add_le_add_right hLen _).trans (Nat.le_add_right ..)

/-- Serialize the routed physical interpreter's public geometry, clocks,
and fixed header from four unary parameters. -/
theorem rspRoutedTagBounds_polytime : ∃ gen : Str → Str, PolyTimeComputable gen ∧
    ∀ r attempts stride base : ℕ, gen (input ![r, attempts, stride, base]) =
      (rspRoutedTagBounds M r attempts stride base).serializationInput := by
  let r (a : Fin 4 → ℕ) := a 0
  let N (a : Fin 4 → ℕ) := a 1
  let stride (a : Fin 4 → ℕ) := a 2
  let base (a : Fin 4 → ℕ) := a 3
  let data (a : Fin 4 → ℕ) := N a * stride a + r a * r a
  let gates (a : Fin 4 → ℕ) := routedTagSlots (r a)
  let reports (a : Fin 4 → ℕ) := 8 * r a ^ 2
  let packet (a : Fin 4 → ℕ) := rspTagPacketBound (r a) (N a)
  have hSide : HasProgram r := argument 0
  have hSquare : HasProgram (fun a => r a * r a) := mul hSide hSide
  have hData : HasProgram data := add (mul (argument 1) (argument 2)) hSquare
  have hReports : HasProgram reports := by
    simpa only [reports, pow_two] using mul (constant 8) hSquare
  have hGates : HasProgram gates := add hReports (mul (constant 3) hSquare)
  have hPacket : HasProgram packet := add
    (mul (constant 2) (add hSide (mul (argument 1) (add (mul (constant 2) (argument 1)) (constant 1)))))
    (constant 2)
  let fields (i : Fin 6) (a : Fin 4 → ℕ) :=
    (![r a, stride a, base a, data a, gates a, reports a] : Fin 6 → ℕ) i
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact hSide
    · exact argument 2
    · exact argument 3
    · exact hData
    · exact hGates
    · exact hReports
  obtain ⟨header, hHeader, hh⟩ := repack_polytime fields hFields
  let headerLen (a : Fin 4 → ℕ) := (cvqcPrivate3_routedHeader (r a) (N a) (stride a) (base a)).length
  have hHeaderEq (a : Fin 4 → ℕ) :
      header (input a) = cvqcPrivate3_routedHeader (r a) (N a) (stride a) (base a) := by
    rw [hh]
    rfl
  have hHeaderLen : HasProgram headerLen :=
    ⟨(fun w => unary w.length) ∘ header, unaryLength_polytime.comp hHeader, fun a => by
      change unary (header (input a)).length = _
      rw [hHeaderEq]⟩
  let len (a : Fin 4 → ℕ) := cvqcPrivate3_routedInputBound (r a) (N a) (stride a) (base a)
  let time (a : Fin 4 → ℕ) := M.time.eval (len a)
  let cap (a : Fin 4 → ℕ) := len a + time a * pushMax M.tm.m +
    (gates a * NativeProgramCode.recordWidth (data a) + reports a * data a)
  have hLen : HasProgram len := add hHeaderLen hPacket
  have hTime : HasProgram time := Padded.polynomial_hasProgram hLen M.time
  have hCap : HasProgram cap := add (add hLen (mul hTime (constant (pushMax M.tm.m))))
    (add (mul hGates (add (constant 5) (add hData hData))) (mul hReports hData))
  let out (i : Fin 7) (a : Fin 4 → ℕ) :=
    (![cap a, time a, data a, gates a, reports a, packet a, headerLen a] : Fin 7 → ℕ) i
  have hOut (i : Fin 7) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hData
    · exact hGates
    · exact hReports
    · exact hPacket
    · exact hHeaderLen
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit w, header w], hEmit.tup2 hHeader, ?_⟩
  intro r₀ N₀ stride₀ base₀
  dsimp only
  rw [he, hHeaderEq]
  rfl

variable (r : ℕ) [NeZero r] (attempts stride : ℕ)

/-- The chronological observable vertex order is the final contiguous data
block in the routed interpreter. -/
def rspRoutedTagOutput : RSPTagVertex r ↪ Fin (attempts * stride + r * r) :=
  (rspTagVertexOrder r).toEmbedding.trans (Fin.natAddEmb (m := r * r) (attempts * stride))

theorem rspRoutedTagOutput_disjoint (base : ℕ) (hStride : base + 9 ≤ stride)
    (p : Fin attempts × Fin 9) (v : RSPTagVertex r) :
    (rspRoutedTagBounds M r attempts stride base).attemptBank attempts hStride
      (Nat.le_add_right ..) p ≠ rspRoutedTagOutput r attempts stride v := by
  intro h
  have hEq := congrArg Fin.val h
  change stride * p.1.val + base + p.2.val = attempts * stride + (rspTagVertexOrder r v).val at hEq
  have hFit := p.2.isLt
  have hBank := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt p.1.isLt)
  rw [Nat.mul_succ, Nat.mul_comm stride attempts] at hBank
  omega

theorem rspRoutedTagEval_gateLength {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (output : RSPTagVertex r ↪ Fin n)
    (hOutput : ∀ p v, bank p ≠ output v) :
    (rspRoutedTagEval bank keep output hOutput).circ.flatten.length = routedTagSlots r := by
  let ports := rspTagIncidenceWire r bank keep
  let source := rspRetainedComputationPorts bank keep
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) (rspChronologicalVertices r)
  have hRoute : (singletonLayers [route]).flatten.length = 3 * (r * r) := by
    have hflat : (singletonLayers [route]).flatten = route := by
      have h := List.flatMap_singleton' route
      simpa only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap] using h
    rw [hflat]
    exact (retainedRouteWord_length source output (fun i j => hOutput (keep i, 0) j) _).trans (by
      simp only [rspChronologicalVertices, List.length_map, List.length_finRange])
  have hBell : (rspTagNativeStep r ports).circ.flatten.length = 8 * r ^ 2 :=
    rspTagEval_gateLength ports
  change ((rspTagNativeStep r ports).circ ++ singletonLayers [route]).flatten.length = routedTagSlots r
  rw [List.flatten_append, List.length_append, hBell, hRoute]
  rfl

theorem rspRoutedTagEval_reportLength {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (output : RSPTagVertex r ↪ Fin n)
    (hOutput : ∀ p v, bank p ≠ output v) :
    (rspRoutedTagEval bank keep output hOutput).outW.length = 8 * r ^ 2 :=
  rspTagNativeStep_report_length r (rspTagIncidenceWire r bank keep)

/-- Direct native program on the common interpreter data bank, with all
geometry determined by the literal verifier's chronological attempt log. -/
def rspRoutedTagEvalOnLog (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) : EvalCircuit :=
  let d := rspRoutedTagBounds M r log.attempts stride base
  let bank := d.attemptBank log.attempts hStride (Nat.le_add_right ..)
  let output := rspRoutedTagOutput r log.attempts stride
  rspRoutedTagEval bank (rspTagChosenAttempts r log hKeep hb hn) output
    (rspRoutedTagOutput_disjoint M r log.attempts stride base hStride)

private theorem cvqcPrivate3_rspRoutedTagBounds_installation (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    packet.length ≤ d.packetLength ∧
      M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap ∧
      E.circ.flatten.length ≤ d.pipeline.gates ∧ E.outW.length = d.pipeline.reports ∧
      f (d.header ++ packet) =
        rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (Nat.le_refl _) := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let bank := d.attemptBank log.attempts hStride (Nat.le_add_right ..)
  let output := rspRoutedTagOutput r log.attempts stride
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let apart := rspRoutedTagOutput_disjoint M r log.attempts stride base hStride
  let packet := rspVerifierTagMessage r log
  have hPacket : packet.length ≤ d.packetLength := rspVerifierTagMessage_length_le r log hb hn
  obtain ⟨hTime, hCap⟩ := rspRoutedTagBounds_compiler_fits M r log.attempts stride base packet hPacket
  have hRaw := hCompiler r stride base (log.attempts * stride) log hKeep hb hn bank output apart
    (fun _ _ => rfl) (fun _ => rfl)
  have hG : E.circ.flatten.length ≤ d.pipeline.gates := (rspRoutedTagEval_gateLength r bank keep output apart).le
  have hR : E.outW.length = d.pipeline.reports := rspRoutedTagEval_reportLength r bank keep output apart
  exact ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩

variable [∀ k, Fintype (M.tm.Γ k)]

/-- The complete padded routed tag round has the direct Bell report effect
for every physical quantum input with its interpreter workspace ready. -/
theorem rspRoutedTagBounds_effect (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (event : Str → Bool) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
      (quad (nativeRoundEffect (d.step A) (rspVerifierTagMessage r log) event) ψ).re =
        (quad (nativeRoundEffect direct [] event) ψ).re := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  obtain ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩ :=
    cvqcPrivate3_rspRoutedTagBounds_installation M r stride hCompiler base log hStride hKeep hb hn
  dsimp only
  intro ψ hReady
  exact d.effect_eq_compiled M packet hPacket hTime hCap E.circ E.outW hG hR hRaw ψ hReady event

/-- Every physical report branch carries exactly the ordered, routed
native state up to the separate interpreter workspace operations. -/
theorem rspRoutedTagBounds_reply_state (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let e := dataWire lay
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady W (fun _ => false) ψ →
      ∀ (report : Qubits (d.step A).outW.length),
        let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
        let selected : QState (d.width A) := fun y =>
          if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
        project (d.step A).outW report (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ)) =
          runLayered (W.preparation d.pipeline.fits p)
            (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc (d.header ++ packet)) selected) ∘
                reportXorBasis lay reply := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  obtain ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩ :=
    cvqcPrivate3_rspRoutedTagBounds_installation M r stride hCompiler base log hStride hKeep hb hn
  dsimp only
  intro ψ hReady
  exact d.compiled_reply_state M packet hPacket hTime hCap E.circ E.outW hG hR hRaw ψ hReady

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeLabelLayout


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def cvqcPrivate4_rawScratch (n : ℕ) : Fin (regularTagWidth n) :=
  cleanWire (n + 1) regularTagCount 0

private def cvqcPrivate4_rawReport (n : ℕ) : Fin 9 ↪ Fin (regularTagWidth n) :=
  (Fin.succEmb 9).trans ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)).trans
    (cleanWire (n + 1) regularTagCount))

private theorem cvqcPrivate4_cleanOffFlag (n : ℕ) (i : Fin regularTagCount) :
    cleanWire (n + 1) regularTagCount i ≠ retainedFlagWire n := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = 0 at h
  omega

private theorem cvqcPrivate4_cleanOffData (n : ℕ) (i : Fin regularTagCount) (j : Fin 9) :
    cleanWire (n + 1) regularTagCount i ≠ retainedDataEmbedding n j := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = j.val + 1 + 1 at h
  omega

/-- Ten of the clean regular-selector ancillas serve as the fresh output
bank and reusable controlled-gate scratch. -/
def retainedLabelLayout (n : ℕ) : LabelLayout (regularTagWidth n) where
  rotation := {
    data := retainedDataEmbedding n
    control := retainedFlagWire n
    scratch := cvqcPrivate4_rawScratch n
    controlOffData := fun j h => retainedFlagWire_outsideData n ⟨j, h.symm⟩
    scratchOffData := cvqcPrivate4_cleanOffData n 0
    distinct := (cvqcPrivate4_cleanOffFlag n 0).symm }
  report := cvqcPrivate4_rawReport n
  reportOffData := fun i => cvqcPrivate4_cleanOffData n ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)
  reportOffFlag := fun i => cvqcPrivate4_cleanOffFlag n ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)
  reportOffScratch := by
    intro i he
    have h := congrArg Fin.val he
    change 58 + (n + 1) + (i.val + 1) = 58 + (n + 1) + 0 at h
    omega

/-- The signed source amplitudes are zero if any reused auxiliary register
has a nonzero value. This holds for arbitrary input and reference states. -/
theorem retainedSignedDataChart_clean {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ)
    (x : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
    (hx : x (cleanWire (n + 1) regularTagCount j) = true) :
    retainedSignedDataChart n v x = 0 := by
  let c : Layered regularTagCount := [[.h 1], [.s 0], [.h 0]]
  have hFlag : centralFlagBasis n 9 = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) c := rfl
  have hApp (a b : Layered (regularTagWidth n)) (ψ : QState (regularTagWidth n)) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  rw [retainedSignedDataChart_apply, retainedDataBasis, hApp, hFlag,
    headedRegularState_eq_regularTagAmplitudes, run_onSelector, run_onSelector, state_apply,
    if_neg (fun h => Bool.false_ne_true ((h j).symm.trans hx))]

theorem retainedBasis_updateData {n : ℕ} (q : Qubits 9) (b : Bool) (m : RetainedMemory n)
    (i : Fin 9) (z : Bool) :
    Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z =
      (retainedLayoutBasis n).symm (Function.update q i z, b, m) := by
  apply (retainedLayoutBasis n).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z
      (retainedDataEmbedding n j) = Function.update q i z j
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun h' => h ((retainedDataEmbedding n).injective h')),
        Function.update_of_ne h, retainedLayoutBasis_symm_data]
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z
        (retainedFlagWire n) = b
    rw [Function.update_of_ne (fun e => retainedFlagWire_outsideData n ⟨i, e.symm⟩),
      retainedLayoutBasis_symm_flag]
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z j.val = m j
    rw [Function.update_of_ne (fun e => j.property.1 ⟨i, e.symm⟩), retainedLayoutBasis_symm_memory]

private theorem cvqcPrivate4_retainedEffects_projectorProduct {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState (regularTagWidth n)) (l : List (Fin 9)) :
    (fun p => applySiteEffects (retainedLabelLayout n).rotation axes v ψ l ((retainedLayoutBasis n).symm p)) =
      projectorProduct (fun i => sourceFlaggedOperator (RetainedMemory n)
          (fun b => sourceSite i (siteEffect (axes i) b (v i)))) l *ᵥ
        (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  induction l with
  | nil =>
    simp [applySiteEffects, projectorProduct]
  | cons i l ih =>
    funext ⟨q, b, m⟩
    simp only [applySiteEffects, projectorProduct, ← Matrix.mulVec_mulVec,
      sourceFlaggedOperator_mulVec, sourceSite_mulVec, siteMix, apply1]
    change (∑ z : Bool, siteEffect (axes i) (((retainedLayoutBasis n).symm (q, b, m))
        (retainedFlagWire n)) (v i) (((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i)) z *
      applySiteEffects (retainedLabelLayout n).rotation axes v ψ l
        (Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z)) = _
    simp only [retainedLayoutBasis_symm_flag, retainedLayoutBasis_symm_data, retainedBasis_updateData]
    refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
    exact congrFun ih (Function.update q i z, b, m)

/-- The product of the nine local source effects acts as the paper's
orientation-dependent extraction projector on the full retained memory. -/
theorem retainedSiteEffects_projector {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    (fun p => applySiteEffects (retainedLabelLayout n).rotation axes v ψ (List.finRange 9)
      ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ
        (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  rw [sourceExtractionProjector_eq_flaggedSites]
  exact cvqcPrivate4_retainedEffects_projectorProduct axes v ψ _

/-- Measuring the fresh native report gives precisely the Kraus action
of the paper's projector on each orientation, coherently retaining all memory. -/
theorem retainedReconstruction_projector {n : ℕ} (axes : Fin 9 → Axis)
    (ψ : QState (regularTagWidth n)) (v : Qubits 9)
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) :
    (fun p => reportSlice (retainedLabelLayout n) v
      (runLayered (reconstructionCircuit (retainedLabelLayout n) axes) ψ)
        ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ
        (fun p => reportSlice (retainedLabelLayout n) (fun _ => false) ψ ((retainedLayoutBasis n).symm p)) := by
  rw [reconstructionCircuit_slice _ _ _ (fun x => hClean x 0) (fun j x => hClean x _)]
  exact retainedSiteEffects_projector axes v _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedDataMarginal


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram HonestSourceEval
open BoundedStackExecution Turing NativeProgramEncoding
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate5_split_replace {m n : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (u : Qubits n) :
    wireSubsetBasisEquiv e (Steane.replaceBits e x u) = (u, (wireSubsetBasisEquiv e x).2) := by
  apply Prod.ext
  · funext i
    exact Steane.replaceBits_inside _ _ _ _
  · funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun s => i.property s)

/-- A basis permutation independent of the retained coordinates preserves
every off-diagonal entry of their reduced density matrix. -/
theorem referenceMarginal_basisPerm {m n : ℕ} (e : Fin n ↪ Fin m) (p : Qubits m ≃ Qubits m)
    (h : ∀ x u, p (Steane.replaceBits e x u) = Steane.replaceBits e (p x) u) (ψ : QState m) :
    referenceMarginal e (Matrix.vecMulVec (ψ ∘ p) (star (ψ ∘ p))) =
      referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) := by
  let split := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let z : Qubits n := fun _ => false
  let q (s : Spectators) := (split (p (split.symm (z, s)))).2
  have hQ (v : Qubits n) (s : Spectators) : p (split.symm (v, s)) = split.symm (v, q s) := by
    have hSwap : Steane.replaceBits e (split.symm (z, s)) v = split.symm (v, s) := by
      apply split.injective
      rw [split.apply_symm_apply]
      simp only [cvqcPrivate5_split_replace, split.apply_symm_apply, split]
    rw [← hSwap, h]
    apply split.injective
    rw [split.apply_symm_apply]
    exact cvqcPrivate5_split_replace e _ v
  have hInjective : Function.Injective q := by
    intro s t hst
    have he := (hQ z s).trans ((congrArg (fun v => split.symm (z, v)) hst).trans (hQ z t).symm)
    exact congrArg Prod.snd (split.symm.injective (p.injective he))
  have hSurjective : Function.Surjective q := Finite.surjective_of_injective hInjective
  let π := Equiv.ofBijective q ⟨hInjective, hSurjective⟩
  ext u v
  let term (s : Spectators) := ψ (split.symm (u, s)) * star (ψ (split.symm (v, s)))
  change (∑ s : Spectators, ψ (p (split.symm (u, s))) * star (ψ (p (split.symm (v, s))))) = ∑ s, term s
  simp only [hQ]
  exact Equiv.sum_comp π term

private def cvqcPrivate5_xorPerm {m : ℕ} (mask : Qubits m) : Qubits m ≃ Qubits m :=
  Function.Involutive.toPerm (f := fun (x : Qubits m) i => xor (x i) (mask i)) (by
    intro x
    funext i
    change xor (xor (x i) (mask i)) (mask i) = x i
    cases x i <;> cases mask i <;> rfl)

private theorem cvqcPrivate5_bankXor_eq {m n : ℕ} (w : Fin n ↪ Fin m) (bits : Qubits n) (x : Qubits m) :
    Steane.replaceBits w x (fun i => xor (x (w i)) (bits i)) =
      cvqcPrivate5_xorPerm (Steane.replaceBits w (fun _ => false) bits) x := by
  funext j
  by_cases h : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := h
    change Steane.replaceBits w x _ (w i) = xor (x (w i)) (Steane.replaceBits w (fun _ => false) bits (w i))
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · change Steane.replaceBits w x _ j = xor (x j) (Steane.replaceBits w (fun _ => false) bits j)
    rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h, Bool.xor_false]

private theorem cvqcPrivate5_referenceMarginal_xorPerm {m n : ℕ} (e : Fin n ↪ Fin m) (mask : Qubits m)
    (hMask : ∀ i, mask (e i) = false) (ψ : QState m) :
    referenceMarginal e (Matrix.vecMulVec (ψ ∘ cvqcPrivate5_xorPerm mask) (star (ψ ∘ cvqcPrivate5_xorPerm mask))) =
      referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) :=
  referenceMarginal_basisPerm e (cvqcPrivate5_xorPerm mask) (fun x u => replace_xor_mask e x mask hMask u) ψ

variable {m n gates reports localWidth cap : ℕ} {L : Layout m n gates reports}

private theorem cvqcPrivate5_referenceMarginal_reportXor (L : Layout m n gates reports) (reply : Qubits reports)
    (ψ : QState m) :
    referenceMarginal (dataWire L) (Matrix.vecMulVec (ψ ∘ reportXorBasis L reply) (star (ψ ∘ reportXorBasis L reply))) =
      referenceMarginal (dataWire L) (Matrix.vecMulVec ψ (star ψ)) := by
  let mask := Steane.replaceBits (reportWire L) (fun _ => false) reply
  have hx : reportXorBasis L reply = cvqcPrivate5_xorPerm mask := funext (cvqcPrivate5_bankXor_eq (reportWire L) reply)
  have hMask (i : Fin n) : mask (dataWire L i) = false := by
    have h := congrFun (reportXorBasis_data L reply (fun _ => false)) i
    rw [hx] at h
    change xor false (mask (dataWire L i)) = false at h
    simpa only [Bool.false_xor] using h
  rw [hx]
  exact cvqcPrivate5_referenceMarginal_xorPerm _ mask hMask ψ

private theorem cvqcPrivate5_referenceMarginal_compilerPrep (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    let prep := runLayered (W.preparation hCap p) ψ
    referenceMarginal (dataWire L) (Matrix.vecMulVec prep (star prep)) =
      referenceMarginal (dataWire L) (Matrix.vecMulVec ψ (star ψ)) := by
  let loader := W.loader hCap
  let before : Qubits m ≃ Qubits m :=
    (Function.Involutive.toPerm (f := NativeWireGather.gatherBasis (addressLoad loader))
      (NativeWireGather.gatherBasis_involution (addressLoad loader))).trans
      (Function.Involutive.toPerm (f := NativeWireGather.gatherBasis (gateLoad loader))
        (NativeWireGather.gatherBasis_involution (gateLoad loader)))
  let bits : Qubits localWidth := fun i => xor (a i) (b i)
  let mask := Steane.replaceBits W.localBank (fun _ => false) bits
  let flip := cvqcPrivate5_xorPerm mask
  let e := dataWire L
  have hFlip (x : Qubits m) :
      flip x = Steane.replaceBits W.localBank x (fun i => xor (x (W.localBank i)) (bits i)) :=
    (cvqcPrivate5_bankXor_eq W.localBank bits x).symm
  have hFix (x : Qubits m) : flip x ∘ W.localBank = a ↔ x ∘ W.localBank = b := by
    have hLocal (i : Fin localWidth) : flip x (W.localBank i) = xor (x (W.localBank i)) (xor (a i) (b i)) := by
      rw [hFlip, Steane.replaceBits_inside]
    constructor
    · intro hh
      funext i
      have hBit : flip x (W.localBank i) = a i := congrFun hh i
      rw [hLocal] at hBit
      change x (W.localBank i) = b i
      cases hx : x (W.localBank i) <;> cases ha : a i <;> cases hb : b i <;> simp_all
    · intro hh
      funext i
      change flip x (W.localBank i) = a i
      rw [hLocal, show x (W.localBank i) = b i from congrFun hh i]
      cases a i <;> cases b i <;> rfl
  have hPrepared : runLayered (W.preparation hCap p) ψ = ψ ∘ before.trans flip := by
    funext x
    rw [W.preparation_run hCap p a b hp ψ hψ]
    let z := before x
    change (if z ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank z a) else 0) = ψ (flip z)
    by_cases h : z ∘ W.localBank = b
    · rw [if_pos h]
      have hSet : flip z = Steane.replaceBits W.localBank z a := by
        funext j
        by_cases hj : ∃ i, W.localBank i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [Steane.replaceBits_inside]
          exact congrFun ((hFix z).mpr h) i
        · rw [hFlip, Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
      rw [hSet]
    · rw [if_neg h, hψ _ (fun hf => h ((hFix z).mp hf))]
  have hMask (i : Fin n) : mask (e i) = false := by
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate j (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  have hBefore (x : Qubits m) (v : Qubits n) :
      before (Steane.replaceBits e x v) = Steane.replaceBits e (before x) v := by
    have hh := HonestSourceEval.Loader.before_data loader (Nat.le_refl n) x v
    have hEmb : (Fin.castLEEmb (Nat.le_refl n)).trans (dataWire loader.eval) = e := by ext i; rfl
    dsimp only at hh
    rw [hEmb] at hh
    exact hh
  rw [hPrepared]
  apply referenceMarginal_basisPerm e (before.trans flip)
  intro x u
  change flip (before (Steane.replaceBits e x u)) = Steane.replaceBits e (flip (before x)) u
  rw [hBefore]
  exact replace_xor_mask e _ mask hMask u

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The physical routed report branch and the corresponding direct native
projection have identical reduced density on the entire shared data bank. -/
theorem rspRoutedTagBounds_reply_marginal {r : ℕ} [NeZero r] (stride : ℕ)
    (hCompiler : RoutedTagCompilerCorrect f) (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let e := dataWire lay
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady W (fun _ => false) ψ →
      ∀ (report : Qubits (d.step A).outW.length),
        let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
        let selected : QState (d.width A) := fun y =>
          if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
        let real := project (d.step A).outW report
          (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ))
        referenceMarginal e (Matrix.vecMulVec real (star real)) =
          referenceMarginal e (Matrix.vecMulVec selected (star selected)) := by
  let A := M.toTM2ComputableAux
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let ws := List.ofFn (d.pipeline.inputWire A)
  let mask := xmask ws (padEnc w)
  have hPacket : packet.length ≤ d.packetLength := rspVerifierTagMessage_length_le r log hb hn
  obtain ⟨hTime, hCap⟩ := rspRoutedTagBounds_compiler_fits M r log.attempts stride base packet hPacket
  obtain ⟨b, hp, _⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  have hMask (i : Fin d.pipeline.data) : mask (e i) = false := by
    change xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  dsimp only
  intro ψ hReady report
  let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
  let selected : QState (d.width A) := fun y =>
    if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
  let real := project (d.step A).outW report
    (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ))
  let φ := loadX ws (padEnc w) ψ
  let loaded := loadX ws (padEnc w) selected
  let prepared := runLayered (W.preparation d.pipeline.fits p) loaded
  have hReal : real = prepared ∘ reportXorBasis lay reply :=
    rspRoutedTagBounds_reply_state M r stride hCompiler base log hStride hKeep hb hn ψ hReady report
  have hLoaded : loaded = fun y => if E.outW.map (y ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) φ y else 0 := by
    funext x
    have hData : cvqcPrivate5_xorPerm mask x ∘ e = x ∘ e := by
      funext i
      change xor (x (e i)) (mask (e i)) = x (e i)
      rw [hMask, Bool.xor_false]
    change (if E.outW.map (cvqcPrivate5_xorPerm mask x ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) ψ (cvqcPrivate5_xorPerm mask x) else 0) = _
    rw [hData, show runLayered (Steane.embedCircuit e E.circ) φ =
      loadX ws (padEnc w) (runLayered (Steane.embedCircuit e E.circ) ψ) from
        load_compiler_commutes_data e E.circ ws (padEnc w) hMask ψ]
    rfl
  have hLocal (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : φ x = 0 := by
    by_contra hnz
    exact hx (d.loaded_ready A w ψ hReady x hnz).1
  have hCompiledLocal (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : loaded x = 0 := by
    rw [hLoaded]
    change (if E.outW.map (x ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) φ x else 0) = 0
    split
    · exact W.embedded_preserves_local_basis E.circ a φ hLocal x hx
    · rfl
  change referenceMarginal e (Matrix.vecMulVec real (star real)) =
    referenceMarginal e (Matrix.vecMulVec selected (star selected))
  rw [hReal, cvqcPrivate5_referenceMarginal_reportXor lay reply]
  have hp' : runLayered p (basisAmplitudes a) = basisAmplitudes b := hp
  exact (cvqcPrivate5_referenceMarginal_compilerPrep W d.pipeline.fits p a b hp' loaded hCompiledLocal).trans
    (cvqcPrivate5_referenceMarginal_xorPerm e mask hMask selected)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeLabelChannel


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Kronecker

/-- Read a specified raw label and keep the output data, flag and remaining
memory indexed in the same coordinates as the input source. -/
noncomputable def retainedReportDensity {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  let e p := Steane.replaceBits (retainedLabelLayout n).report ((retainedLayoutBasis n).symm p) v
  ρ.submatrix e e

private theorem cvqcPrivate6_retainedReportDensity_dyad {n : ℕ} (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n)) :
    retainedReportDensity v (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec
        (fun p => reportSlice (retainedLabelLayout n) v ψ ((retainedLayoutBasis n).symm p))
        (star (fun p => reportSlice (retainedLabelLayout n) v φ ((retainedLayoutBasis n).symm p))) := by
  ext x y
  simp [retainedReportDensity, reportSlice, Matrix.vecMulVec_apply]

/-- The unnormalized labelled density branch of the native measurement is
the exact double-sided ideal projector, including on off-diagonal source dyads. -/
theorem retainedReconstruction_dyad {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
      (Matrix.vecMulVec ψ (star φ))) =
      P * retainedReportDensity (fun _ => false) (Matrix.vecMulVec ψ (star φ)) * Pᴴ := by
  simp only [nativeWordChannel_dyad, cvqcPrivate6_retainedReportDensity_dyad,
    retainedReconstruction_projector _ _ _ hψ, retainedReconstruction_projector _ _ _ hφ,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIdealRoutedComputation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

variable {r n : ℕ} [NeZero r]

/-- The ordered computation factor of the ideal retained source bank. -/
def rspIdealRoutedComputation (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    QState (r * r) :=
  fun u => ∏ v : RSPTagVertex r,
    sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0)
      (u (rspTagVertexOrder r v))

/-- After every literal Bell answer, the ideal chronological source leaves
its product of computation qubits on the public output addresses. All
report-dependent amplitudes live on the complementary coordinates. -/
theorem rspIdealRoutedReply_factor (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw : Str) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let step := rspTagRoutedStep bank keep output hOutput
    let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    ∃ rest : QState n, (∀ x v b, rest (Function.update x (output v) b) = rest x) ∧
      (fun x => if step.outW.map x = raw then runLayered step.circ input x else 0) =
        fun x => rspIdealRoutedComputation log hKeep (x ∘ e) * rest x := by
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let step := rspTagRoutedStep bank keep output hOutput
  let ports := rspTagIncidenceWire r bank keep
  let tag := rspTagNativeStep r ports
  let source := rspRetainedComputationPorts bank keep
  let perm := retainedRoutePerm source output (rspChronologicalVertices r)
  let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let factor (x : Qubits n) :=
    ∏ v : RSPTagVertex r,
      sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0) (x (source v))
  let rest₀ (x : Qubits n) := factor x * unused x
  let label (p : RSPTagEdge r × Bool) := rspTagPrivateLabel r log (rspTagPort r p)
  let evaluated (x : Qubits n) := ∏ edge : RSPTagEdge r,
    tagBellAmplitude (label (edge, false)) (label (edge, true)) (x (ports (edge, false))) (x (ports (edge, true)))
  let rest (x : Qubits n) := if step.outW.map x = raw then evaluated (x ∘ perm) * unused (x ∘ perm) else 0
  have hOff (v : RSPTagVertex r) (p : RSPTagEdge r × Bool) : source v ≠ ports p := by
    let q := rspTagPort r p
    intro he
    have h := congrArg Prod.snd (bank.injective he)
    exact (Fin.succ_ne_zero q.2) h.symm
  obtain ⟨hRest, hInput⟩ := chronologicalBankInput_factor r log hKeep hb hn bank unused hUnused
  have hCircuit := rspTagRoutedStep_run bank keep output hOutput input
  have hMove : ∀ v, perm (source v) = output v := hCircuit.2.1
  refine ⟨rest, ?_, ?_⟩
  · intro x v b
    have hRead : step.outW.map (Function.update x (output v) b) = step.outW.map x := by
      apply List.map_congr_left
      intro pos hp
      change pos ∈ List.ofFn (ports ∘ (rspTagReportOrder r).symm) at hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      let q := rspTagPort r ((rspTagReportOrder r).symm j)
      exact Function.update_of_ne (hOutput (keep q.1, q.2.succ) v) b x
    have hUpdate : Function.update x (output v) b ∘ perm = Function.update (x ∘ perm) (source v) b := by
      funext j
      change Function.update x (output v) b (perm j) = _
      by_cases hj : j = source v
      · subst j
        rw [hMove, Function.update_self, Function.update_self]
      · have hj' : perm j ≠ output v := fun h => hj (perm.injective (h.trans (hMove v).symm))
        rw [Function.update_of_ne hj', Function.update_of_ne hj]
        rfl
    have hEvaluated : evaluated (Function.update (x ∘ perm) (source v) b) = evaluated (x ∘ perm) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Function.update_of_ne (hOff v (j, false)).symm, Function.update_of_ne (hOff v (j, true)).symm]
    unfold rest
    rw [hRead, hUpdate, hEvaluated]
    change (if step.outW.map x = raw then evaluated (x ∘ perm) *
        unused (Function.update (x ∘ perm) (bank (keep v, 0)) b) else 0) = _
    rw [hUnused]
  · funext x
    have hFactor : factor (x ∘ perm) = rspIdealRoutedComputation log hKeep (x ∘ e) := by
      apply Finset.prod_congr rfl
      intro v _
      have he : e (rspTagVertexOrder r v) = output v := by simp [e]
      change sourceTagAmplitude _ (x (perm (source v))) = sourceTagAmplitude _ (x (e (rspTagVertexOrder r v)))
      rw [he, hMove]
    have hRun : runLayered step.circ input x = evaluated (x ∘ perm) * rest₀ (x ∘ perm) := by
      have h := congrFun hCircuit.1 x
      change runLayered step.circ input x = runLayered tag.circ input (x ∘ perm) at h
      have hi : input = honestTagInput r ports label rest₀ := hInput
      rw [h, hi]
      exact rspTagNativeStep_run_product r ports label rest₀ hRest (x ∘ perm)
    change (if step.outW.map x = raw then runLayered step.circ input x else 0) =
      rspIdealRoutedComputation log hKeep (x ∘ e) * rest x
    rw [hRun]
    unfold rest rest₀
    rw [hFactor]
    split <;> ring

private theorem cvqcPrivate7_invariant_replace_of_update {m k : ℕ} (e : Fin k ↪ Fin m) (F : QState m)
    (hF : ∀ x i b, F (Function.update x (e i) b) = F x) (x : Qubits m) (u : Qubits k) :
    F (Steane.replaceBits e x u) = F x := by
  let write (l : List (Fin k)) := l.foldr (fun i y => Function.update y (e i) (u i)) x
  have hInvariant (l : List (Fin k)) : F (write l) = F x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change F (Function.update (write l) (e i) (u i)) = F x
      rw [hF, ih]
  have hInside (l : List (Fin k)) (i : Fin k) : write l (e i) = if i ∈ l then u i else x (e i) := by
    induction l with
    | nil => simp [write]
    | cons j l ih =>
      change Function.update (write l) (e j) (u j) (e i) = _
      by_cases hi : i = j
      · subst j
        simp
      · rw [Function.update_of_ne (fun he => hi (e.injective he)), ih]
        simp only [List.mem_cons, hi, false_or]
  have hOutside (l : List (Fin k)) (j : Fin m) (hj : j ∉ Set.range e) : write l j = x j := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change Function.update (write l) (e i) (u i) j = _
      rw [Function.update_of_ne (fun he => hj ⟨i, he.symm⟩), ih]
  have hWrite : write (List.finRange k) = Steane.replaceBits e x u := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hInside, if_pos (List.mem_finRange i), Steane.replaceBits_inside]
    · rw [hOutside _ _ hj]
      exact (Steane.replaceBits_outside _ _ _ _ hj).symm
  rw [← hWrite, hInvariant]

theorem referenceMarginal_of_product {m k : ℕ} (e : Fin k ↪ Fin m) (base : QState k) (rest ψ : QState m)
    (hψ : ∀ x, ψ x = base (x ∘ e) * rest x)
    (hRest : ∀ x i b, rest (Function.update x (e i) b) = rest x) (hNorm : bornWeight base = 1) :
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec base (star base) := by
  let q := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let other (s : Spectators) := rest (q.symm ((fun _ => false), s))
  have hState (u : Qubits k) (s : Spectators) : ψ (q.symm (u, s)) = base u * other s := by
    let x := q.symm ((fun _ => false), s)
    have hReplace : Steane.replaceBits e x u = q.symm (u, s) := by
      apply q.injective
      rw [q.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact Steane.replaceBits_inside _ _ _ _
      · funext j
        exact (Steane.replaceBits_outside _ _ _ _ j.property).trans
          (congrFun (congrArg Prod.snd (q.apply_symm_apply ((fun _ => false), s))) j)
    have he : q.symm (u, s) ∘ e = u := congrArg Prod.fst (q.apply_symm_apply (u, s))
    have hOther : rest (q.symm (u, s)) = other s := by
      rw [← hReplace]
      exact cvqcPrivate7_invariant_replace_of_update e rest hRest x u
    rw [hψ, he, hOther]
  have hMass : bornWeight ψ = bornWeight other := by
    unfold bornWeight
    rw [← q.symm.sum_comp (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type]
    simp_rw [hState, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    change bornWeight base * bornWeight other = bornWeight other
    rw [hNorm, one_mul]
  ext u v
  change (∑ s : Spectators, ψ (q.symm (u, s)) * star (ψ (q.symm (v, s)))) =
    (bornWeight ψ : ℂ) * (base u * star (base v))
  rw [hMass]
  unfold bornWeight
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have hSq : other s * star (other s) = (↑(‖other s‖ ^ 2) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [hState, hState, star_mul, ← hSq]
  ring

theorem sourceTagAmplitude_bornWeight (w : Axis) (label : Bool) :
    bornWeight (sourceTagAmplitude (w, label)) = 1 := by
  have hEntry := sourceTagAmplitude_density (w, label)
  have hTrace := sourceTagState_trace w label
  let amp := sourceTagAmplitude (w, label)
  have he (b : Bool) : ((‖amp b‖ ^ 2 : ℝ) : ℂ) = sourceTagState (w, label) b b := by
    rw [← hEntry, Matrix.vecMulVec_apply, Pi.star_apply]
    change ((‖amp b‖ ^ 2 : ℝ) : ℂ) = amp b * star (amp b)
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  exact_mod_cast (by rw [Complex.ofReal_sum]; simp only [he]; exact hTrace :
    ((∑ b : Bool, ‖amp b‖ ^ 2 : ℝ) : ℂ) = 1)

theorem bornWeight_qubit_product {k : ℕ} (amp : Fin k → Bool → ℂ)
    (hNorm : ∀ i, bornWeight (amp i) = 1) :
    bornWeight (fun u : Qubits k => ∏ i, amp i (u i)) = 1 := by
  unfold bornWeight
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i b => ‖amp i b‖ ^ 2)]
  change (∏ i, bornWeight (amp i)) = 1
  simp only [hNorm, Finset.prod_const_one]

theorem rspIdealRoutedComputation_norm (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    bornWeight (rspIdealRoutedComputation log hKeep) = 1 := by
  let entry (i : Fin (r * r)) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
  let amp (i : Fin (r * r)) := sourceTagAmplitude ((entry i).axes 0, (entry i).label 0)
  have hVec (u : Qubits (r * r)) : rspIdealRoutedComputation log hKeep u = ∏ i, amp i (u i) := by
    have h := (rspTagVertexOrder r).prod_comp (fun i => amp i (u i))
    simpa only [rspIdealRoutedComputation, amp, entry, Equiv.symm_apply_apply] using h
  rw [funext hVec]
  exact bornWeight_qubit_product amp (fun i => sourceTagAmplitude_bornWeight _ _)

/-- A raw Bell report scales the normalized ideal computation product
by exactly that branch's Born weight. -/
theorem rspIdealRoutedReply_marginal (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw : Str) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let step := rspTagRoutedStep bank keep output hOutput
    let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if step.outW.map x = raw then runLayered step.circ input x else 0
    let base := rspIdealRoutedComputation log hKeep
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec base (star base) := by
  obtain ⟨rest, hRest, hψ⟩ := rspIdealRoutedReply_factor log hKeep hb hn bank output hOutput unused hUnused raw
  dsimp only
  exact referenceMarginal_of_product _ _ rest _ (congrFun hψ)
    (fun x i b => hRest x ((rspTagVertexOrder r).symm i) b) (rspIdealRoutedComputation_norm log hKeep)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeLabelIdeal


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Matrix Kronecker ComplexOrder

private def cvqcPrivate8_reportMemoryWire (n : ℕ) (i : Fin 9) : RetainedMemoryWire n :=
  ⟨(retainedLabelLayout n).report i,
    fun ⟨j, h⟩ => (retainedLabelLayout n).reportOffData i j h.symm,
    (retainedLabelLayout n).reportOffFlag i⟩

private noncomputable def cvqcPrivate8_reportMask (n : ℕ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ := by
  classical
  exact (1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ
    Matrix.diagonal (fun p : Bool × RetainedMemory n =>
      if ∀ i, p.2 (cvqcPrivate8_reportMemoryWire n i) = false then 1 else 0)

private theorem cvqcPrivate8_reportMask_diagonal (n : ℕ) :
    cvqcPrivate8_reportMask n = Matrix.diagonal (fun p : Qubits 9 × (Bool × RetainedMemory n) =>
      if ∀ i, p.2.2 (cvqcPrivate8_reportMemoryWire n i) = false then 1 else 0) := by
  classical
  ext ⟨x, b, d⟩ ⟨y, e, f⟩
  by_cases hx : x = y <;> by_cases hb : b = e <;> by_cases hd : d = f <;>
    simp [cvqcPrivate8_reportMask, hx, hb, hd]

private theorem cvqcPrivate8_reportMask_commutes {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9) :
    Commute (cvqcPrivate8_reportMask n) (sourceExtractionProjector axes v (RetainedMemory n)) := by
  classical
  unfold Commute SemiconjBy sourceExtractionProjector cvqcPrivate8_reportMask
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hc (b : Bool) :
      Matrix.diagonal (fun p : Bool × RetainedMemory n =>
        if ∀ i, p.2 (cvqcPrivate8_reportMemoryWire n i) = false then (1 : ℂ) else 0) *
        flagProjector (RetainedMemory n) b =
      flagProjector (RetainedMemory n) b *
        Matrix.diagonal (fun p : Bool × RetainedMemory n =>
          if ∀ i, p.2 (cvqcPrivate8_reportMemoryWire n i) = false then (1 : ℂ) else 0) := by
    unfold flagProjector
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    exact mul_comm _ _
  rw [hc, hc]

/-- Restoring the clean memory slots after extracting their nine fresh
classical bits keeps the output in the same memory space as the ideal source. -/
noncomputable def retainedAnswerBlock {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  cvqcPrivate8_reportMask n * retainedReportDensity v ρ * cvqcPrivate8_reportMask n

private theorem cvqcPrivate8_reportMask_conjTranspose (n : ℕ) : (cvqcPrivate8_reportMask n)ᴴ = cvqcPrivate8_reportMask n := by
  classical
  rw [cvqcPrivate8_reportMask_diagonal, Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext p
  change star (if ∀ i, p.2.2 (cvqcPrivate8_reportMemoryWire n i) = false then (1 : ℂ) else 0) = _
  split <;> simp only [star_one,star_zero]

/-- Reading the label and clearing its original slots preserves
Hermiticity even on differences of incoming densities. -/
theorem retainedAnswerBlock_isHermitian {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (hρ : ρ.IsHermitian) :
    (retainedAnswerBlock v ρ).IsHermitian := by
  have hSlice : (retainedReportDensity v ρ).IsHermitian := hρ.submatrix _
  simpa only [retainedAnswerBlock, cvqcPrivate8_reportMask_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (cvqcPrivate8_reportMask n) hSlice

set_option maxHeartbeats 1200000 in
/-- Reading the reported label and restoring its clean slots preserves
positive semidefiniteness for any incoming density. -/
theorem retainedAnswerBlock_posSemidef {n : ℕ} (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (hρ : ρ.PosSemidef) :
    (retainedAnswerBlock v ρ).PosSemidef := by
  have hSlice : (retainedReportDensity v ρ).PosSemidef := hρ.submatrix _
  have h := hSlice.mul_mul_conjTranspose_same (cvqcPrivate8_reportMask n)
  rw [cvqcPrivate8_reportMask_conjTranspose] at h
  exact h

/-- The measured answer is held in its external record and the original
answer workspace has been reversibly cleared. -/
noncomputable def retainedRecordedKet {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    Qubits 9 × (Bool × RetainedMemory n) → ℂ :=
  fun p => if ∀ i, ((retainedLayoutBasis n).symm p) ((retainedLabelLayout n).report i) = false then
    ψ (Steane.replaceBits (retainedLabelLayout n).report ((retainedLayoutBasis n).symm p) v) else 0

set_option maxHeartbeats 1100000 in
/-- Reading and clearing the reconstructed answer on a pair of physical
kets produces the exact conditional matrix, including all references. -/
theorem retainedAnswerBlock_vecMulVec {n : ℕ} (v : Qubits 9) (ψ φ : QState (regularTagWidth n)) :
    retainedAnswerBlock v (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec (retainedRecordedKet v ψ) (star (retainedRecordedKet v φ)) := by
  classical
  ext p q
  unfold retainedAnswerBlock retainedReportDensity retainedRecordedKet
  rw [cvqcPrivate8_reportMask_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply]
  have hb (u : Qubits 9 × (Bool × RetainedMemory n)) (i : Fin 9) :
      (retainedLayoutBasis n).symm u ((retainedLabelLayout n).report i) = u.2.2 (cvqcPrivate8_reportMemoryWire n i) := by
    exact retainedLayoutBasis_symm_memory u (cvqcPrivate8_reportMemoryWire n i)
  simp only [hb]
  split <;> split <;> simp_all

private theorem cvqcPrivate8_reportMask_mulVec_slice {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    cvqcPrivate8_reportMask n *ᵥ (fun p => reportSlice (retainedLabelLayout n) v ψ ((retainedLayoutBasis n).symm p)) =
      retainedRecordedKet v ψ := by
  rw [cvqcPrivate8_reportMask_diagonal]
  funext p
  rw [Matrix.mulVec_diagonal]
  have h (i : Fin 9) :
      (retainedLayoutBasis n).symm p ((retainedLabelLayout n).report i) = p.2.2 (cvqcPrivate8_reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory p (cvqcPrivate8_reportMemoryWire n i)
  simp only [retainedRecordedKet,h,reportSlice]
  split <;> simp only [zero_mul,one_mul]

/-- The native retained source has no mass outside the clean auxiliary
registers that are reused by the reconstructed answer. -/
def RetainedCleanDensity {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) : Prop :=
  ∀ x y j, x (cleanWire (n + 1) regularTagCount j) = true ∨
    y (cleanWire (n + 1) regularTagCount j) = true → ρ x y = 0

private theorem cvqcPrivate8_retainedLabel_report_isClean {n : ℕ} (i : Fin 9) :
    (retainedLabelLayout n).report i =
      cleanWire (n + 1) regularTagCount ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ) :=
  rfl

private theorem cvqcPrivate8_replaceBits_id_of {m k : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m)
    (v : Qubits k) (h : ∀ i, x (e i) = v i) : Steane.replaceBits e x v = x := by
  funext j
  by_cases he : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := he
    rw [Steane.replaceBits_inside, h]
  · exact Steane.replaceBits_outside _ _ _ _ he

theorem retainedAnswerBlock_zero {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    retainedAnswerBlock (fun _ => false) ρ = retainedLayoutMatrix ρ := by
  classical
  ext ⟨x, b, d⟩ ⟨y, e, f⟩
  unfold retainedAnswerBlock retainedReportDensity retainedLayoutMatrix
  rw [cvqcPrivate8_reportMask_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply]
  let x' := (retainedLayoutBasis n).symm (x, b, d)
  let y' := (retainedLayoutBasis n).symm (y, e, f)
  change ((if ∀ i, d (cvqcPrivate8_reportMemoryWire n i) = false then 1 else 0) *
        ρ (Steane.replaceBits (retainedLabelLayout n).report x' (fun _ => false))
          (Steane.replaceBits (retainedLabelLayout n).report y' (fun _ => false))) *
      (if ∀ i, f (cvqcPrivate8_reportMemoryWire n i) = false then 1 else 0) = ρ x' y'
  have hX (i : Fin 9) : x' ((retainedLabelLayout n).report i) = d (cvqcPrivate8_reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory (x, b, d) (cvqcPrivate8_reportMemoryWire n i)
  have hY (i : Fin 9) : y' ((retainedLabelLayout n).report i) = f (cvqcPrivate8_reportMemoryWire n i) :=
    retainedLayoutBasis_symm_memory (y, e, f) (cvqcPrivate8_reportMemoryWire n i)
  by_cases hd : ∀ i, d (cvqcPrivate8_reportMemoryWire n i) = false
  · by_cases hf : ∀ i, f (cvqcPrivate8_reportMemoryWire n i) = false
    · rw [if_pos hd, if_pos hf, one_mul, mul_one, cvqcPrivate8_replaceBits_id_of _ _ _ (fun i => (hX i).trans (hd i)),
        cvqcPrivate8_replaceBits_id_of _ _ _ (fun i => (hY i).trans (hf i))]
    · simp only [hf, if_false, mul_zero]
      push Not at hf
      rcases hf with ⟨j, hj⟩
      have h := (hY j).trans (Bool.eq_true_of_not_eq_false hj)
      rw [cvqcPrivate8_retainedLabel_report_isClean] at h
      exact (hρ x' y' _ (Or.inr h)).symm
  · simp only [hd, if_false, zero_mul]
    push Not at hd
    rcases hd with ⟨j, hj⟩
    have h := (hX j).trans (Bool.eq_true_of_not_eq_false hj)
    rw [cvqcPrivate8_retainedLabel_report_isClean] at h
    exact (hρ x' y' _ (Or.inl h)).symm

set_option maxHeartbeats 2000000 in
/-- For every clean native incoming ket, writing the fresh label and
restoring its work cells realizes the paper's retained projector
including its amplitude phase and residual memory. -/
theorem retainedRecordedKet_reconstruction {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) :
    retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout n) axes) ψ) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ (ψ ∘ (retainedLayoutBasis n).symm) := by
  rw [← cvqcPrivate8_reportMask_mulVec_slice]
  rw [retainedReconstruction_projector axes ψ v hψ,Matrix.mulVec_mulVec,(cvqcPrivate8_reportMask_commutes axes v).eq,
    ← Matrix.mulVec_mulVec,cvqcPrivate8_reportMask_mulVec_slice]
  have hZero : retainedRecordedKet (fun _ => false) ψ = ψ ∘ (retainedLayoutBasis n).symm := by
    funext p
    let x := (retainedLayoutBasis n).symm p
    change (if ∀ i, x ((retainedLabelLayout n).report i) = false then
      ψ (Steane.replaceBits (retainedLabelLayout n).report x (fun _ => false)) else 0) = ψ x
    by_cases hc : ∀ i, x ((retainedLabelLayout n).report i) = false
    · rw [if_pos hc,cvqcPrivate8_replaceBits_id_of _ _ _ hc]
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨j,hj⟩ := hc
      exact (hψ x _ (by rw [← cvqcPrivate8_retainedLabel_report_isClean]; exact Bool.eq_true_of_not_eq_false hj)).symm
  rw [hZero]


private theorem cvqcPrivate8_dyad_clean {n : ℕ} (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    RetainedCleanDensity (Matrix.vecMulVec ψ (star φ)) := by
  intro x y j h
  rcases h with hx | hy
  · simp [Matrix.vecMulVec_apply, hψ x j hx]
  · simp [Matrix.vecMulVec_apply, hφ y j hy]

private theorem cvqcPrivate8_retainedAnswerBlock_dyad {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ φ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0)
    (hφ : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → φ x = 0) :
    let J := reconstructionCircuit (retainedLabelLayout n) axes
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (nativeWordChannel J (Matrix.vecMulVec ψ (star φ))) =
      P * retainedLayoutMatrix (Matrix.vecMulVec ψ (star φ)) * P := by
  dsimp only
  rw [← retainedAnswerBlock_zero _ (cvqcPrivate8_dyad_clean ψ φ hψ hφ)]
  unfold retainedAnswerBlock
  rw [retainedReconstruction_dyad axes v ψ φ hψ hφ, sourceExtractionProjector_hermitian]
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  let R := cvqcPrivate8_reportMask n
  let D := retainedReportDensity (fun _ => false) (Matrix.vecMulVec ψ (star φ))
  have hPR : R * P = P * R := (cvqcPrivate8_reportMask_commutes axes v).eq
  change R * (P * D * P) * R = P * (R * D * R) * P
  calc
    _ = (R * P) * D * (P * R) := by simp only [Matrix.mul_assoc]
    _ = (P * R) * D * (R * P) := congrArg₂ (fun a b => a * D * b) hPR hPR.symm
    _ = _ := by simp only [Matrix.mul_assoc]

private noncomputable def cvqcPrivate8_cleanDelta {n : ℕ} (x : Qubits (regularTagWidth n)) :
    QState (regularTagWidth n) := by
  classical
  exact fun y => if y = x ∧ ∀ j, y (cleanWire (n + 1) regularTagCount j) = false then 1 else 0

private theorem cvqcPrivate8_cleanDelta_clean {n : ℕ} (x y : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
    (hy : y (cleanWire (n + 1) regularTagCount j) = true) : cvqcPrivate8_cleanDelta x y = 0 := by
  classical
  exact if_neg (fun h => Bool.false_ne_true ((h.2 j).symm.trans hy))

private theorem cvqcPrivate8_cleanDensity_dyad_sum {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    ρ = ∑ x : Qubits (regularTagWidth n), ∑ y : Qubits (regularTagWidth n),
      ρ x y • Matrix.vecMulVec (cvqcPrivate8_cleanDelta x) (star (cvqcPrivate8_cleanDelta y)) := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, cvqcPrivate8_cleanDelta, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases ha : ∀ j, a (cleanWire (n + 1) regularTagCount j) = false
      · by_cases hb : ∀ j, b (cleanWire (n + 1) regularTagCount j) = false
        · simp [ha, hb]
        · push Not at hb
          obtain ⟨j, hj⟩ := hb
          simp [hρ a b j (Or.inr (Bool.eq_true_of_not_eq_false hj))]
      · push Not at ha
        obtain ⟨j, hj⟩ := ha
        simp [hρ a b j (Or.inl (Bool.eq_true_of_not_eq_false hj))]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem cvqcPrivate8_submatrix_sum {ι κ I : Type*} [Fintype I]
    (f : I → Matrix ι ι ℂ) (e : κ → ι) :
    (∑ i, f i).submatrix e e = ∑ i, (f i).submatrix e e := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

private theorem cvqcPrivate8_submatrix_smul_apply {ι κ : Type*} (z : ℂ) (A : Matrix ι ι ℂ) (e : κ → ι) :
    (z • A).submatrix e e = z • A.submatrix e e := rfl

/-- Native readout, equipped with the same answer and memory domains as the
ideal channel, agrees with the double-sided source projector on any clean
input density. -/
theorem retainedAnswerBlock_projector {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    let J := reconstructionCircuit (retainedLabelLayout n) axes
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (nativeWordChannel J ρ) = P * retainedLayoutMatrix ρ * P := by
  classical
  let J := reconstructionCircuit (retainedLabelLayout n) axes
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  have hSum := cvqcPrivate8_cleanDensity_dyad_sum ρ hρ
  change retainedAnswerBlock v (nativeWordChannel J ρ) = P * retainedLayoutMatrix ρ * P
  rw [hSum]
  have hScalar (z : ℂ) (D : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      nativeWordChannel J (z • D) = z • nativeWordChannel J D := by
    simp [nativeWordChannel]
  simp only [map_sum, hScalar]
  have hLin (M : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      retainedAnswerBlock v M =
        cvqcPrivate8_reportMask n * retainedReportDensity v M * cvqcPrivate8_reportMask n := rfl
  simp only [hLin, retainedReportDensity, retainedLayoutMatrix, cvqcPrivate8_submatrix_sum,
    cvqcPrivate8_submatrix_smul_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (ρ x y • ·) ?_
  exact cvqcPrivate8_retainedAnswerBlock_dyad axes v _ _ (cvqcPrivate8_cleanDelta_clean x) (cvqcPrivate8_cleanDelta_clean y)

/-- The input to the native replacement measurement, after the eighteen
data averages and the separate flag dephasing. -/
noncomputable def nativeDephaseTwirl {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  fairNativeWord (bitPhaseWord (retainedFlagWire n)) (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ)

theorem nativeDephaseTwirl_clean {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) : RetainedCleanDensity (nativeDephaseTwirl ρ) := by
  classical
  intro x y j h
  have hj : cleanWire (n + 1) regularTagCount j ∉ Set.range (retainedDataEmbedding n) := by
    rintro ⟨i, hi⟩
    have hVal := congrArg Fin.val hi
    change i.val + 1 + 1 = 58 + (n + 1) + j.val at hVal
    omega
  rw [nativeDephaseTwirl, nativeFullTwirl_uniformData_dephasedFlag]
  split
  · simp only [uniformOnWires, Matrix.of_apply]
    split
    · rw [Finset.sum_eq_zero, mul_zero]
      intro r _
      apply hρ _ _ j
      rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
      exact h
    · rfl
  · rfl

theorem physicalRetainedSourceDensity_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9) :
    RetainedCleanDensity (physicalRetainedSourceDensity S κ L first B prep anchor q) := by
  intro x y j h
  simp only [physicalRetainedSourceDensity, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact cvqcPrivate8_dyad_clean _ _ (fun a i ha => retainedSignedDataChart_clean _ a i ha)
    (fun a i ha => retainedSignedDataChart_clean _ a i ha) x y j h

/-- The actual three native operations leave a classical answer and the
orientation-controlled projected state on the retained source. -/
noncomputable def nativeReconstructedIdealSource {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Qubits 9 × (Bool × RetainedMemory n)))
      (Qubits 9 × (Qubits 9 × (Bool × RetainedMemory n))) ℂ :=
  ∑ v : Qubits 9, Matrix.single v v (1 : ℂ) ⊗ₖ
    retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes)
      (nativeDephaseTwirl ρ))

/-- Section 12's exact ideal preparation is the actual uniform data twirl,
flag average, and native projective readout of the retained reference state. -/
theorem nativeReconstructedIdealSource_eq {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    nativeReconstructedIdealSource axes ρ =
      idealSource retainedLayoutMatrix (sourceBankState axes) (fun v => (sourceBankState axes v).map star) ρ := by
  unfold nativeReconstructedIdealSource idealSource
  apply Finset.sum_congr rfl
  intro v _
  rw [retainedAnswerBlock_projector _ _ _ (nativeDephaseTwirl_clean ρ hρ),
    show retainedLayoutMatrix (nativeDephaseTwirl ρ) = dephaseDepolarizedSource (retainedLayoutMatrix ρ)
      from nativeDephaseTwirl_eq_ideal ρ]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeClassicalLabel


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

/-- Native phase words erase interference between different answer values
when their independently uniform choice bits are forgotten. -/
def reportPhaseWord {m : ℕ} : {k : ℕ} → (Fin k → Fin m) → Qubits k → Layered m
  | 0, _, _ => []
  | _ + 1, e, r =>
      (if r 0 then bitPhaseWord (e 0) else []) ++ reportPhaseWord (fun j => e j.succ) (Fin.tail r)

theorem reportPhaseWord_size {m k : ℕ} (e : Fin k → Fin m) (r : Qubits k) :
    numInstr (reportPhaseWord e r) ≤ 2 * k := by
  induction k with
  | zero => simp [reportPhaseWord, numInstr]
  | succ k ih =>
    have h := ih (fun j => e j.succ) (Fin.tail r)
    have hAdd (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
    have hPhase : numInstr (if r 0 then bitPhaseWord (e 0) else []) ≤ 2 := by
      split <;> simp [bitPhaseWord, numInstr]
    rw [reportPhaseWord, hAdd]
    omega

noncomputable def dephaseReport {m : ℕ} : {k : ℕ} → (Fin k → Fin m) →
    Matrix (Qubits m) (Qubits m) ℂ → Matrix (Qubits m) (Qubits m) ℂ
  | 0, _ => id
  | _ + 1, e => fun ρ =>
      dephaseReport (fun j => e j.succ) (fairNativeWord (bitPhaseWord (e 0)) ρ)

theorem dephaseReport_apply {m k : ℕ} (e : Fin k → Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) (x y : Qubits m) :
    dephaseReport e ρ x y = if x ∘ e = y ∘ e then ρ x y else 0 := by
  classical
  induction k generalizing ρ with
  | zero =>
    have h : x ∘ e = y ∘ e := funext fun i => i.elim0
    simp [dephaseReport, h]
  | succ k ih =>
    let e' : Fin k → Fin m := fun j => e j.succ
    change dephaseReport e' (fairNativeWord (bitPhaseWord (e 0)) ρ) x y = _
    rw [ih, nativeBitDephase_apply]
    dsimp only [e']
    have he : x ∘ e = y ∘ e ↔ x (e 0) = y (e 0) ∧
        x ∘ (fun j : Fin k => e j.succ) = y ∘ (fun j : Fin k => e j.succ) := by
      constructor
      · intro h
        exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
      · rintro ⟨h₀, ht⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h₀
        · exact congrFun ht j
    by_cases h₀ : x (e 0) = y (e 0) <;>
      by_cases ht : x ∘ (fun j : Fin k => e j.succ) = y ∘ (fun j : Fin k => e j.succ) <;>
      simp [he, h₀, ht]

private theorem cvqcPrivate9_sum_controlSplit {k : ℕ} {E : Type*} [AddCommMonoid E] (f : Qubits (k + 1) → E) :
    (∑ r, f r) = ∑ b : Bool, ∑ r : Qubits k, f (controlCons b r) := by
  let g (p : Bool × Qubits k) := f (controlCons p.1 p.2)
  have h := Fintype.sum_equiv (controlSplit k).symm g f (fun _ => rfl)
  exact h.symm.trans (Fintype.sum_prod_type g)

/-- Averaging the literal native phase circuits equals computational-basis
dephasing of the specified report register, for arbitrary input matrices. -/
theorem reportPhaseWord_average {m k : ℕ} (e : Fin k → Fin m)
    (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    ((1 / 2 : ℝ) ^ k) • ∑ r : Qubits k, nativeWordChannel (reportPhaseWord e r) ρ =
      dephaseReport e ρ := by
  classical
  induction k generalizing ρ with
  | zero =>
    simp [dephaseReport, reportPhaseWord]
  | succ k ih =>
    rw [cvqcPrivate9_sum_controlSplit, dephaseReport]
    let e' : Fin k → Fin m := fun j => e j.succ
    let g (b : Bool) := if b then nativeWordChannel (bitPhaseWord (e 0)) ρ else ρ
    have hTerm (b : Bool) (r : Qubits k) :
        nativeWordChannel (reportPhaseWord e (controlCons b r)) ρ =
          nativeWordChannel (reportPhaseWord e' r) (g b) := by
      change nativeWordChannel ((if b then bitPhaseWord (e 0) else []) ++ reportPhaseWord e' r) ρ = _
      rw [nativeWordChannel_append, LinearMap.comp_apply]
      cases b <;> simp [g]
    simp only [hTerm]
    rw [Finset.sum_comm]
    simp only [← map_sum]
    rw [pow_succ, ← smul_smul, Finset.smul_sum]
    simp only [← map_smul]
    have hFair : (1 / 2 : ℝ) • ∑ b : Bool, g b = fairNativeWord (bitPhaseWord (e 0)) ρ := by
      simp [g, fairNativeWord, add_comm]
    rw [ih, hFair]

/-- The literal circuit indexed by coins for a newly classical reconstructed
answer, followed by any continuation written for the physical retained layout. -/
def classicalReconstructionWord {n : ℕ} (axes : Fin 9 → Axis) (r : Qubits 9)
    (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  (reconstructionCircuit (retainedLabelLayout n) axes ++ reportPhaseWord (retainedLabelLayout n).report r) ++ c

theorem classicalReconstructionWord_size {n : ℕ} (axes : Fin 9 → Axis) (r : Qubits 9)
    (c : Layered (regularTagWidth n)) :
    numInstr (classicalReconstructionWord axes r c) ≤ 48771 + numInstr c := by
  have h := reconstructionCircuit_size_le (retainedLabelLayout n) axes
  have hPhase := reportPhaseWord_size (retainedLabelLayout n).report r
  have hAdd (a b : Layered (regularTagWidth n)) : numInstr (a ++ b) = numInstr a + numInstr b := by
    simp [numInstr]
  simp only [classicalReconstructionWord, hAdd]
  omega

/-- The density on the native physical layout after writing a fresh report
and forgetting its phase coins. -/
noncomputable def classicalReconstruction {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  dephaseReport (retainedLabelLayout n).report
    (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ)

theorem classicalReconstruction_apply {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (x y : Qubits (regularTagWidth n)) :
    classicalReconstruction axes ρ x y =
      if x ∘ (retainedLabelLayout n).report = y ∘ (retainedLabelLayout n).report then
        nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ x y else 0 :=
  dephaseReport_apply _ _ _ _

/-- Reading any one newly classical answer gives the same projected
density as the ideal source measurement, with the answer slots reset. -/
theorem classicalReconstruction_branch {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hρ : RetainedCleanDensity ρ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    retainedAnswerBlock v (classicalReconstruction axes ρ) = P * retainedLayoutMatrix ρ * P := by
  have hSame : retainedReportDensity v (classicalReconstruction axes ρ) =
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (z : Qubits (regularTagWidth n)) :
        Steane.replaceBits (retainedLabelLayout n).report z v ∘ (retainedLabelLayout n).report = v := by
      funext j
      exact Steane.replaceBits_inside _ _ _ j
    simp only [he, if_true]
  have hEq : retainedAnswerBlock v (classicalReconstruction axes ρ) =
      retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    unfold retainedAnswerBlock
    rw [hSame]
  rw [hEq]
  exact retainedAnswerBlock_projector axes v ρ hρ

/-- The random native reconstruction implements the exact classical report
channel in any subsequent native acceptance experiment. -/
theorem classicalReconstruction_acceptance {n : ℕ} (axes : Fin 9 → Axis)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ 9) * ∑ r : Qubits 9, nativeWordReadout (classicalReconstructionWord axes r c) answer ρ =
      nativeWordReadout c answer (classicalReconstruction axes ρ) := by
  unfold classicalReconstruction
  rw [← reportPhaseWord_average]
  simp only [classicalReconstructionWord, nativeWordReadout_append, nativeWordChannel_append,
    LinearMap.comp_apply, map_smul, map_sum, smul_eq_mul]

/-- If the native comparisons are secure for every choice of reconstruction
coins, they remain secure after making its fresh label classical. -/
theorem classicalReconstruction_acceptance_abs_le {n : ℕ} (axes : Fin 9 → Axis)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (Δ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) (ε : ℝ)
    (h : ∀ r : Qubits 9, |nativeWordReadout (classicalReconstructionWord axes r c) answer Δ| ≤ ε) :
    |nativeWordReadout c answer (classicalReconstruction axes Δ)| ≤ ε := by
  rw [← classicalReconstruction_acceptance, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ 9) * ∑ r : Qubits 9,
        |nativeWordReadout (classicalReconstructionWord axes r c) answer Δ| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ 9) * ∑ _r : Qubits 9, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h r) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Qubits, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      norm_num
      ring

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativePreparationProjector


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag ExtendedPauli
open scoped Matrix

/-- Amplitudes of the concrete chart in its data, orientation and memory basis. -/
noncomputable def retainedLayoutState (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (Qubits 9 × (Bool × RetainedMemory n) → ℂ) where
  toFun ψ p := retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm p)
  map_add' ψ φ := by
    funext p
    rw [map_add]
    rfl
  map_smul' a ψ := by
    funext p
    rw [map_smul]
    rfl

private theorem cvqcPrivate10_retainedLayoutState_apply {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ)
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    retainedLayoutState n ψ p = retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm p) := rfl

private theorem cvqcPrivate10_retainedDataWire_eq (n : ℕ) (i : Fin 9) :
    retainedDataWire n i = retainedDataEmbedding n i := rfl

private noncomputable def cvqcPrivate10_localOrientation (w : Axis) (b : Bool) : Matrix Bool Bool ℂ :=
  if b then (localCanonicalAxis w).map star else localCanonicalAxis w

private noncomputable def cvqcPrivate10_liftAxis (M : Type*) [DecidableEq M] (i : Fin 9) (w : Axis) :
    Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ :=
  sourceFlaggedOperator M (fun b => sourceSite i (cvqcPrivate10_localOrientation w b))

private noncomputable def cvqcPrivate10_equatorialScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cvqcPrivate10_localOrientation_diagonalAxis (plus b : Bool) :
    cvqcPrivate10_localOrientation (if plus then G else F) b =
      cvqcPrivate10_equatorialScale • (cvqcPrivate10_localOrientation Y b + (if plus then 1 else (-1 : ℂ)) • cvqcPrivate10_localOrientation X b) := by
  have hX : localCanonicalAxis X = pauliX := rfl
  have hY : localCanonicalAxis Y = pauliY := rfl
  have hF : localCanonicalAxis F = sourceAxisF := rfl
  have hG : localCanonicalAxis G = sourceAxisG := rfl
  cases plus <;> cases b <;>
    ext x y <;>
    simp [cvqcPrivate10_localOrientation, hX, hY, hF, hG, sourceAxisF, sourceAxisG, cvqcPrivate10_equatorialScale, Complex.real_smul,
      sub_eq_add_neg] <;> ring

private theorem cvqcPrivate10_liftAxis_diagonalAxis (M : Type*) [DecidableEq M] (i : Fin 9) (plus : Bool) :
    cvqcPrivate10_liftAxis M i (if plus then G else F) =
      cvqcPrivate10_equatorialScale • (cvqcPrivate10_liftAxis M i Y + (if plus then 1 else (-1 : ℂ)) • cvqcPrivate10_liftAxis M i X) := by
  have h : (fun b => sourceSite i (cvqcPrivate10_localOrientation (if plus then G else F) b)) =
      fun b => cvqcPrivate10_equatorialScale • (sourceSite i (cvqcPrivate10_localOrientation Y b) +
        (if plus then 1 else (-1 : ℂ)) • sourceSite i (cvqcPrivate10_localOrientation X b)) := by
    funext b
    rw [cvqcPrivate10_localOrientation_diagonalAxis, sourceSite_smul, sourceSite_add, sourceSite_smul]
  simp only [cvqcPrivate10_liftAxis]
  rw [h, sourceFlaggedOperator_smul, sourceFlaggedOperator_add, sourceFlaggedOperator_smul]

theorem canonicalParity_diagonalAxis {A : Type*} [Fintype A] [DecidableEq A] (i : Fin 9) (plus : Bool) :
    canonicalAxisParity (A := A) (if plus then G else F) (coordinateMask i) =
      cvqcPrivate10_equatorialScale • (canonicalAxisParity Y (coordinateMask i) +
        (if plus then 1 else (-1 : ℂ)) • canonicalAxisParity X (coordinateMask i)) := by
  let E := sourceCanonicalChart 9 A
  have hE : Eᴴ * E = 1 := sourceCanonicalChart_isometry 9 A
  let U (w : Axis) := canonicalAxisParity (A := A) w (coordinateMask i)
  have hU (w : Axis) : E * U w = cvqcPrivate10_liftAxis (ChartWord 9 × MinusBasis 9 A) i w * E :=
    sourceCanonicalChart_coordinate w i
  have h : E * U (if plus then G else F) =
      E * (cvqcPrivate10_equatorialScale • (U Y + (if plus then 1 else (-1 : ℂ)) • U X)) := by
    rw [hU, cvqcPrivate10_liftAxis_diagonalAxis]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hU]
  have hh := congrArg (fun M => Eᴴ * M) h
  simpa only [← Matrix.mul_assoc, hE, Matrix.one_mul] using hh

private theorem cvqcPrivate10_retainedLayoutState_X {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity X (coordinateMask i) *ᵥ ψ) =
      cvqcPrivate10_liftAxis (RetainedMemory n) i X *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : X ≠ F ∧ X ≠ G),
    show pauliAxisWord X (coordinateMask i) = xWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  simp only [cvqcPrivate10_retainedLayoutState_apply, retainedSignedDataChart_X, run_bitFlipWord, cvqcPrivate10_retainedDataWire_eq,
    cvqcPrivate10_liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec, bitFlip, flipAt,
    retainedLayoutBasis_symm_data, retainedBasis_updateData]
  cases b <;> cases q i <;>
    simp [cvqcPrivate10_localOrientation, localCanonicalAxis, X, pauliX]

private theorem cvqcPrivate10_retainedLayoutState_Z {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity Z (coordinateMask i) *ᵥ ψ) =
      cvqcPrivate10_liftAxis (RetainedMemory n) i Z *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : Z ≠ F ∧ Z ≠ G),
    show pauliAxisWord Z (coordinateMask i) = zWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  simp only [cvqcPrivate10_retainedLayoutState_apply, retainedSignedDataChart_Z, run_bitPhaseWord, cvqcPrivate10_retainedDataWire_eq,
    cvqcPrivate10_liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec, bitPhase, retainedLayoutBasis_symm_data]
  cases b <;> cases h : q i <;>
    simp [cvqcPrivate10_localOrientation, localCanonicalAxis, Z, pauliZ, answerSign]
  all_goals rw [← h, Function.update_eq_self]

private theorem cvqcPrivate10_minusY_product {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    minusSectorAction (yWord (coordinateMask i)) *ᵥ ψ =
      Complex.I • (sourceConjugationFlag *ᵥ (minusSectorAction (xWord (coordinateMask i)) *ᵥ
        (minusSectorAction (zWord (coordinateMask i)) *ᵥ ψ))) := by
  have h := congrArg (fun x : MinusBasis 9 (Qubits n) → ℂ => Complex.I • x)
    (sourceConjugationFlag_product (Qubits n) i ψ)
  rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul] at h
  exact h.symm

private theorem cvqcPrivate10_retainedLayoutState_Y {n : ℕ} (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity Y (coordinateMask i) *ᵥ ψ) =
      cvqcPrivate10_liftAxis (RetainedMemory n) i Y *ᵥ retainedLayoutState n ψ := by
  rw [canonicalAxisParity_pauli _ _ (by decide : Y ≠ F ∧ Y ≠ G),
    show pauliAxisWord Y (coordinateMask i) = yWord (coordinateMask i) from rfl]
  funext ⟨q, b, m⟩
  rw [cvqcPrivate10_retainedLayoutState_apply, cvqcPrivate10_minusY_product, map_smul, retainedSignedDataChart_flag, retainedSignedDataChart_X,
    retainedSignedDataChart_Z,
    run_bitPhaseWord, run_bitFlipWord, run_bitPhaseWord]
  simp only [cvqcPrivate10_retainedLayoutState_apply, cvqcPrivate10_liftAxis, sourceFlaggedOperator_mulVec, sourceSite_mulVec,
    Pi.smul_apply, smul_eq_mul, cvqcPrivate10_retainedDataWire_eq, bitPhase, bitFlip, flipAt,
    retainedLayoutBasis_symm_flag, retainedLayoutBasis_symm_data, Function.update_self, retainedBasis_updateData]
  cases b <;> cases h : q i <;>
    simp [cvqcPrivate10_localOrientation, localCanonicalAxis, Y, pauliY, answerSign, h] <;> ring

private theorem cvqcPrivate10_retainedLayoutState_axis {n : ℕ} (w : Axis) (i : Fin 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalAxisParity w (coordinateMask i) *ᵥ ψ) =
      cvqcPrivate10_liftAxis (RetainedMemory n) i w *ᵥ retainedLayoutState n ψ := by
  have hW : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G :=
    (by decide : ∀ w : Axis, w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G) w
  have hExtra (plus : Bool) :
      retainedLayoutState n (canonicalAxisParity (if plus then G else F) (coordinateMask i) *ᵥ ψ) =
      cvqcPrivate10_liftAxis (RetainedMemory n) i (if plus then G else F) *ᵥ retainedLayoutState n ψ := by
    rw [canonicalParity_diagonalAxis, cvqcPrivate10_liftAxis_diagonalAxis]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, map_smul, map_add, cvqcPrivate10_retainedLayoutState_X, cvqcPrivate10_retainedLayoutState_Y]
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · exact cvqcPrivate10_retainedLayoutState_X i ψ
  · exact cvqcPrivate10_retainedLayoutState_Y i ψ
  · exact cvqcPrivate10_retainedLayoutState_Z i ψ
  · exact hExtra false
  · exact hExtra true

private theorem cvqcPrivate10_liftSiteEffect (M : Type*) [DecidableEq M] (i : Fin 9) (w : Axis) (v : Bool) :
    sourceFlaggedOperator M (fun b => sourceSite i (siteEffect w b v)) =
      controlProjection (cvqcPrivate10_liftAxis M i w) v := by
  have hState : sourceTagState (w, v) = controlProjection (localCanonicalAxis w) v :=
    sourceTagState_formula w v
  have hConj : (controlProjection (localCanonicalAxis w) v).map star =
      controlProjection ((localCanonicalAxis w).map star) v := by
    have hTwo : star (2 : ℂ) = 2 := by simp [← Complex.ofReal_ofNat]
    ext x y
    cases x <;> cases y <;> cases v <;>
      norm_num [controlProjection, answerSign, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hTwo, show (starRingEnd ℂ) 2 = 2 from hTwo] <;> ring
  have hEffect (b : Bool) : siteEffect w b v = controlProjection (cvqcPrivate10_localOrientation w b) v := by
    cases b
    · exact hState
    · exact (congrArg (fun U : Matrix Bool Bool ℂ => U.map star) hState).trans hConj
  simp only [hEffect, cvqcPrivate10_liftAxis, controlProjection, sourceSite_smul, sourceSite_add, sourceSite_one,
    sourceFlaggedOperator_smul, sourceFlaggedOperator_add, sourceFlaggedOperator_one]

private theorem cvqcPrivate10_preparationBit_coordinate (i : Fin 9) (lab : Str) :
    preparationReportedParity (coordinateMask i) lab = preparationBits lab i := by
  change dotBits (preparationBits lab) (coordinateMask i) = preparationBits lab i
  have h : dotBits (preparationBits lab) (coordinateMask i) = dotBits (coordinateMask i) (preparationBits lab) := by
    unfold dotBits
    exact Finset.sum_congr rfl fun j _ => Bool.and_comm _ _
  exact h.trans (dotBits_coordinate_left _ i)

/-- The literal physical source extraction intertwines the exact canonical
preparation projector for every one of the five basis choices at every site. -/
theorem retainedLayoutState_projector {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ) =
      sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n) *ᵥ
        retainedLayoutState n ψ := by
  let K := retainedLayoutState n
  let p (i : Fin 9) := preparationCoordinateEffect (Qubits n) axes lab i
  let q (i : Fin 9) := sourceFlaggedOperator (RetainedMemory n)
    (fun b => sourceSite i (siteEffect (axes i) b (preparationBits lab i)))
  have hSite (i : Fin 9) (u : MinusBasis 9 (Qubits n) → ℂ) : K (p i *ᵥ u) = q i *ᵥ K u := by
    unfold p q preparationCoordinateEffect
    rw [canonicalMixedParity_coordinate, cvqcPrivate10_preparationBit_coordinate, cvqcPrivate10_liftSiteEffect]
    simp only [controlProjection, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      map_smul, map_add, K, cvqcPrivate10_retainedLayoutState_axis]
  rw [sourceExtractionProjector_eq_flaggedSites]
  change K (projectorProduct p (List.finRange 9) *ᵥ ψ) =
    projectorProduct q (List.finRange 9) *ᵥ K ψ
  generalize List.finRange 9 = sites
  induction sites with
  | nil => simp [projectorProduct]
  | cons i sites ih =>
    simp only [projectorProduct, ← Matrix.mulVec_mulVec, hSite, ih]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeRetainedDefectFlag


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def cvqcPrivate11_cleanWireAt (n : ℕ) : Fin regularTagCount ↪ Fin (regularTagWidth n) :=
  cleanWire (n + 1) regularTagCount

/-- The G/B result occupies a fresh clean wire next to the rotation scratch. -/
def retainedDefectWire (n : ℕ) : Fin (regularTagWidth n) := cvqcPrivate11_cleanWireAt n 1

private def cvqcPrivate11_dataPattern (n : ℕ) (v : Qubits 9) : List (Fin (regularTagWidth n) × Bool) :=
  List.ofFn fun j => (retainedDataEmbedding n j, v j)

private abbrev cvqcPrivate11_MatchFlagIndex (n : ℕ) (v : Qubits 9) :=
  Fin ((cvqcPrivate11_dataPattern n v ++ [(retainedDefectWire n, true)]).length + 1)

private def cvqcPrivate11_flagSlot (n : ℕ) (v : Qubits 9) : cvqcPrivate11_MatchFlagIndex n v ↪ Fin regularTagCount where
  toFun j := ⟨4 + j.val, by
    have hj := j.isLt
    simp [cvqcPrivate11_dataPattern] at hj
    have hBudget : 15 ≤ regularTagCount := by decide
    omega⟩
  inj' _ _ h := Fin.ext (by
    have he := congrArg Fin.val h
    change 4 + _ = 4 + _ at he
    omega)

private theorem cvqcPrivate11_clean_ne_clean (n : ℕ) {i j : Fin regularTagCount} (h : i ≠ j) :
    cvqcPrivate11_cleanWireAt n i ≠ cvqcPrivate11_cleanWireAt n j := fun he => h ((cvqcPrivate11_cleanWireAt n).injective he)

private theorem cvqcPrivate11_clean_ne_data (n : ℕ) (i : Fin regularTagCount) (j : Fin 9) :
    cvqcPrivate11_cleanWireAt n i ≠ retainedDataEmbedding n j := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = j.val + 1 + 1 at h
  omega

private theorem cvqcPrivate11_clean_ne_control (n : ℕ) (i : Fin regularTagCount) :
    cvqcPrivate11_cleanWireAt n i ≠ retainedFlagWire n := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = 0 at h
  omega

private theorem cvqcPrivate11_slot_ne_small {n : ℕ} {v : Qubits 9} (j : cvqcPrivate11_MatchFlagIndex n v) (i : Fin regularTagCount)
    (hi : i.val < 4) : cvqcPrivate11_flagSlot n v j ≠ i := by
  intro he
  have h := congrArg Fin.val he
  change 4 + j.val = i.val at h
  omega

private theorem cvqcPrivate11_withMarker_wire {n : ℕ} {v : Qubits 9} (t : Fin (regularTagWidth n) × Bool)
    (ht : t ∈ cvqcPrivate11_dataPattern n v ++ [(retainedDefectWire n, true)]) :
    (∃ j : Fin 9, t.1 = retainedDataEmbedding n j) ∨ t.1 = retainedDefectWire n := by
  rcases List.mem_append.mp ht with hd | hf
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (congrArg Prod.fst (List.mem_singleton.mp hf))

private theorem cvqcPrivate11_withMarker_off_clean {n : ℕ} {v : Qubits 9} (t : Fin (regularTagWidth n) × Bool)
    (ht : t ∈ cvqcPrivate11_dataPattern n v ++ [(retainedDefectWire n, true)])
    (i : Fin regularTagCount) (hi : i ≠ 1) : t.1 ≠ cvqcPrivate11_cleanWireAt n i := by
  rcases cvqcPrivate11_withMarker_wire t ht with ⟨j, hj⟩ | hf
  · rw [hj]
    exact (cvqcPrivate11_clean_ne_data n i j).symm
  · rw [hf]
    exact (cvqcPrivate11_clean_ne_clean n hi).symm

private def cvqcPrivate11_retainedMatcher (n : ℕ) (v : Qubits 9) : NativeLiteralMatch.Layout (regularTagWidth n) where
  pattern := cvqcPrivate11_dataPattern n v
  target := retainedDefectWire n
  zero := cvqcPrivate11_cleanWireAt n 2
  borrow := cvqcPrivate11_cleanWireAt n 3
  flags := (cvqcPrivate11_flagSlot n v).trans (cvqcPrivate11_cleanWireAt n)
  zero_ne_borrow := cvqcPrivate11_clean_ne_clean n (by decide)
  flags_ne_zero := fun j => cvqcPrivate11_clean_ne_clean n (cvqcPrivate11_slot_ne_small j 2 (by decide))
  flags_ne_borrow := fun j => cvqcPrivate11_clean_ne_clean n (cvqcPrivate11_slot_ne_small j 3 (by decide))
  data_ne_zero := fun t ht => cvqcPrivate11_withMarker_off_clean t ht 2 (by decide)
  data_ne_borrow := fun t ht => cvqcPrivate11_withMarker_off_clean t ht 3 (by decide)
  data_ne_flags := fun t ht j => cvqcPrivate11_withMarker_off_clean t ht (cvqcPrivate11_flagSlot n v j) (cvqcPrivate11_slot_ne_small j 1 (by decide))
  pattern_ne_target := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (cvqcPrivate11_clean_ne_data n 1 j).symm

/-- This layout reuses fifteen initialized regular-selector wires and the
existing retained-orientation and data wires. -/
def retainedDefectLayout (n : ℕ) (v : Qubits 9) : DefectLayout (regularTagWidth n) where
  rotation := (retainedLabelLayout n).rotation
  matcher := cvqcPrivate11_retainedMatcher n v
  flagOffData := cvqcPrivate11_clean_ne_data n 1
  flagOffControl := cvqcPrivate11_clean_ne_control n 1
  flagOffScratch := cvqcPrivate11_clean_ne_clean n (by decide)
  zeroOffData := cvqcPrivate11_clean_ne_data n 2
  flagsOffData := fun a => cvqcPrivate11_clean_ne_data n (cvqcPrivate11_flagSlot n v a)

theorem retainedDefect_matches (n : ℕ) (v : Qubits 9) (x : Qubits (regularTagWidth n)) :
    NativeLiteralMatch.patternMatches (retainedDefectLayout n v).matcher x =
      decide (x ∘ (retainedDefectLayout n v).rotation.data = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [retainedDefectLayout, cvqcPrivate11_retainedMatcher, NativeLiteralMatch.patternMatches, cvqcPrivate11_dataPattern,
    List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact decide_eq_true (funext fun j => h _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact congrFun (of_decide_eq_true h) j

/-- The concrete extracted-register flag keeps exactly the matching state
and leaves the whole rejection projection coherent. -/
theorem retainedDefectCircuit_slice {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) (b : Bool) (x : Qubits (regularTagWidth n)) :
    let L := retainedDefectLayout n v
    let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
    runLayered (defectCircuit L axes) ψ (Function.update x (retainedDefectWire n) b) =
      (if b then good else ψ - good) (Function.update x (retainedDefectWire n) false) := by
  let L := retainedDefectLayout n v
  let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
  have hScratch (y : Qubits (regularTagWidth n)) (hy : y L.rotation.scratch = true) : ψ y = 0 :=
    hClean y 0 hy
  have hMatchScratch (y : Qubits (regularTagWidth n)) (hy : NativeLiteralMatch.dirty L.matcher y) : ψ y = 0 := by
    rcases hy with hz | ⟨j, hj⟩
    · exact hClean y 2 hz
    · exact hClean y (cvqcPrivate11_flagSlot n v j) hj
  have he := defectCircuit_slice L axes ψ hScratch hMatchScratch (fun y hy => hClean y 1 hy) b x
  change _ = (if b then good else ψ - good) (Function.update x (retainedDefectWire n) false)
  refine he.trans ?_
  cases b
  · exact congrFun (defectBranch_false_eq_siteEffects L axes v ψ hScratch (retainedDefect_matches n v)) _
  · exact congrFun (defectBranch_true_eq_siteEffects L axes v ψ hScratch (retainedDefect_matches n v)) _

/-- Selecting the single physical flag, then clearing its output coordinate,
gives exactly the paper's (P_{Wv}) or (I-P_{Wv}) on the nine data sites,
orientation flag and complete reference memory. -/
theorem retainedDefectCircuit_projector {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState (regularTagWidth n))
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) (b : Bool) :
    let L := retainedDefectLayout n v
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    (fun p =>
      let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then (0 : ℂ) else
        runLayered (defectCircuit L axes) ψ (Function.update x (retainedDefectWire n) b)) =
      (if b then P else 1 - P) *ᵥ (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  let L := retainedDefectLayout n v
  let f := retainedDefectWire n
  let good := applySiteEffects L.rotation axes v ψ (List.finRange 9)
  let projectGood := sourceExtractionProjector axes v (RetainedMemory n)
  let xIn := fun p => ψ ((retainedLayoutBasis n).symm p)
  have hGood : (fun p => good ((retainedLayoutBasis n).symm p)) = projectGood *ᵥ xIn :=
    retainedSiteEffects_projector axes v ψ
  have hψZero (x : Qubits (regularTagWidth n)) (hx : x f = true) : ψ x = 0 := hClean x 1 hx
  have hGoodZero := applySiteEffects_zero_track L.rotation axes v (List.finRange 9) f L.flagOffData ψ hψZero
  have hPhysical (x : Qubits (regularTagWidth n)) :
      (if x f then 0 else runLayered (defectCircuit L axes) ψ (Function.update x f b)) =
      (if b then good else ψ - good) x := by
    cases hx : x f
    · have hu : Function.update x f false = x := by
        rw [← hx, Function.update_eq_self]
      simp only [Bool.false_eq_true, if_false]
      exact (retainedDefectCircuit_slice axes v ψ hClean b x).trans (congrArg _ hu)
    · have hZero : (if b then good else ψ - good) x = 0 := by
        cases b <;> simp [hGoodZero x hx, hψZero x hx, good]
      simp only [if_true, hZero]
  change (fun p =>
    if (retainedLayoutBasis n).symm p f then 0 else
      runLayered (defectCircuit L axes) ψ (Function.update ((retainedLayoutBasis n).symm p) f b)) =
    (if b then projectGood else 1 - projectGood) *ᵥ xIn
  trans (fun p => (if b then good else ψ - good) ((retainedLayoutBasis n).symm p))
  · exact funext fun p => hPhysical ((retainedLayoutBasis n).symm p)
  · cases b
    · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact congrArg (xIn - ·) hGood
    · exact hGood

/-- The binary projection uses a constant number of native instructions,
independent of the adversary's retained memory size. -/
theorem retainedDefectCircuit_numInstr_le (n : ℕ) (axes : Fin 9 → Axis) (v : Qubits 9) :
    numInstr (defectCircuit (retainedDefectLayout n v) axes) ≤ 96066 := by
  simpa [retainedDefectLayout, cvqcPrivate11_retainedMatcher, cvqcPrivate11_dataPattern] using
    defectCircuit_numInstr_le (retainedDefectLayout n v) axes

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeControlledDefectFlag


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeControlledGates
open scoped Classical

private theorem cvqcPrivate12_embedCircuit_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

/-- Apply the complete G/B instrument only at an active marked position.
The active bit is an immutable control outside the instrument's data. -/
def controlledRetainedDefectCircuit {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) : Layered m :=
  C.circuit (defectCircuit (retainedDefectLayout n v) axes).flatten

theorem controlledRetainedDefectCircuit_apply {n m : ℕ}
    (C : ControlledWordLayout (regularTagWidth n) m) (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState m) (x : Qubits m) (hScratch : x C.scratch = false) :
    runLayered (controlledRetainedDefectCircuit C axes v) ψ x =
      if x C.control then runLayered (Steane.embedCircuit C.data
        (defectCircuit (retainedDefectLayout n v) axes)) ψ x else ψ x := by
  rw [controlledRetainedDefectCircuit, ControlledWordLayout.run _ _ _ _ hScratch,
    runLayered_eq_runLayer_flatten, cvqcPrivate12_embedCircuit_flatten]

theorem controlledRetainedDefectCircuit_valid {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) :
    ∀ l ∈ controlledRetainedDefectCircuit C axes v, LayerOk l := C.circuit_valid _

theorem controlledRetainedDefectCircuit_numInstr_le {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) :
    numInstr (controlledRetainedDefectCircuit C axes v) ≤ 75 * 96066 := by
  apply (C.circuit_numInstr_le _).trans
  apply Nat.mul_le_mul_left
  simpa only [numInstr, List.length_flatten] using retainedDefectCircuit_numInstr_le n axes v

set_option maxHeartbeats 400000 in
/-- On each spectator fiber, active marks have the exact complete G/B
Kraus projections. An inactive mark acts as identity and its fresh outcome
bit remains clean. -/
theorem controlledRetainedDefectCircuit_slice {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) (ψ : QState m) (x : Qubits m)
    (hScratch : x C.scratch = false)
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits C.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ C.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits C.data x z)
    let good := applySiteEffects (retainedDefectLayout n v).rotation axes v φ (List.finRange 9)
    runLayered (controlledRetainedDefectCircuit C axes v) ψ (Function.update x (C.data flag) b) =
      if x C.control then (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  let flag := retainedDefectWire n
  let y := x ∘ C.data
  let z := Function.update x (C.data flag) b
  let φ : QState (regularTagWidth n) := fun a => ψ (Steane.replaceBits C.data x a)
  let good := applySiteEffects (retainedDefectLayout n v).rotation axes v φ (List.finRange 9)
  have hCtrl : z C.control = x C.control := Function.update_of_ne (C.controlOffData flag) b x
  have hS : z C.scratch = false := (Function.update_of_ne (C.scratchOffData flag) b x).trans hScratch
  have hRead : z ∘ C.data = Function.update y flag b := by
    funext j
    by_cases h : j = flag
    · subst j
      exact (Function.update_self (C.data flag) b x).trans (Function.update_self flag b y).symm
    · exact (Function.update_of_ne (fun he => h (C.data.injective he)) b x).trans
        (Function.update_of_ne h b y).symm
  have hFiber : (fun a => ψ (Steane.replaceBits C.data z a)) = φ := by
    funext a
    apply congrArg ψ
    funext j
    by_cases h : j ∈ Set.range C.data
    · obtain ⟨i, rfl⟩ := h
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]
      exact Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x
  have hReplace : Steane.replaceBits C.data x (z ∘ C.data) = z := by
    funext j
    by_cases h : j ∈ Set.range C.data
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ i
    · exact (Steane.replaceBits_outside _ _ _ _ h).trans
        (Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x).symm
  change runLayered (controlledRetainedDefectCircuit C axes v) ψ z =
    if x C.control then (if b then good else φ - good) (Function.update y flag false)
    else if b then 0 else φ (Function.update y flag false)
  rw [controlledRetainedDefectCircuit_apply C axes v ψ z hS, hCtrl]
  apply if_congr Iff.rfl ?_ ?_
  · rw [Steane.runEmbedded_apply, hFiber, hRead]
    exact retainedDefectCircuit_slice axes v φ hClean b y
  · have hCompletion : ψ z = φ (Function.update y flag b) := by
      rw [← hRead]
      exact (congrArg ψ hReplace).symm
    apply hCompletion.trans
    cases b
    · rfl
    · exact hClean (Function.update y flag true) 1 (Function.update_self flag true y)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeGoodReconstruction


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix Kronecker

theorem sourceProjector_orthogonal {M : Type*} [Fintype M] [DecidableEq M]
    (axes : Fin 9 → Axis) (v u : Qubits 9) :
    sourceExtractionProjector axes v M * sourceExtractionProjector axes u M =
      if v = u then sourceExtractionProjector axes v M else 0 := by
  by_cases he : v = u
  · subst u
    rw [if_pos rfl, sourceExtractionProjector_idempotent]
  · have hA := sourceBankState_mul axes v u
    rw [if_neg he] at hA
    have hMap : (sourceBankState axes v).map star * (sourceBankState axes u).map star = 0 := by
      ext x y
      have h := congrArg (fun A : Matrix (Qubits 9) (Qubits 9) ℂ => star (A x y)) hA
      simpa [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using h
    rw [if_neg he]
    unfold sourceExtractionProjector
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hA, hMap,
      flagProjector_mul, Bool.false_eq_true, Bool.true_eq_false, if_false, Matrix.kronecker_zero,
      Matrix.zero_kronecker, zero_add, add_zero]

private theorem cvqcPrivate13_retainedLayoutMatrix_dyad {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutMatrix (Matrix.vecMulVec (retainedSignedDataChart n ψ)
      (star (retainedSignedDataChart n ψ))) =
      Matrix.vecMulVec (retainedLayoutState n ψ) (star (retainedLayoutState n ψ)) := by
  ext x y
  rfl

/-- If a signed source branch passed the virtual preparation projector, the
native replacement measurement returns its original decoded label with certainty. -/
theorem goodSourceBranch_reconstructed {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (v : Qubits 9) (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
    let ρ := Matrix.vecMulVec (retainedSignedDataChart n u) (star (retainedSignedDataChart n u))
    retainedAnswerBlock v (classicalReconstruction axes ρ) =
      if v = preparationBits lab then retainedLayoutMatrix ρ else 0 := by
  dsimp only
  let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ ψ
  let state := retainedSignedDataChart n u
  let ρ := Matrix.vecMulVec state (star state)
  have hClean : RetainedCleanDensity ρ := by
    intro x y j h
    rcases h with hx | hy
    · have h0 : state x = 0 := retainedSignedDataChart_clean u x j hx
      simp only [ρ, Matrix.vecMulVec_apply, h0, zero_mul]
    · have h0 : state y = 0 := retainedSignedDataChart_clean u y j hy
      simp only [ρ, Matrix.vecMulVec_apply, Pi.star_apply, h0, star_zero, mul_zero]
  let P (v : Qubits 9) := sourceExtractionProjector axes v (RetainedMemory n)
  change retainedAnswerBlock v (classicalReconstruction axes ρ) = _
  rw [classicalReconstruction_branch axes v ρ hClean]
  have hρ : retainedLayoutMatrix ρ = Matrix.vecMulVec (retainedLayoutState n u) (star (retainedLayoutState n u)) :=
    cvqcPrivate13_retainedLayoutMatrix_dyad u
  rw [hρ]
  have hAct : P v *ᵥ retainedLayoutState n u =
      if v = preparationBits lab then retainedLayoutState n u else 0 := by
    simp only [u, retainedLayoutState_projector, P, Matrix.mulVec_mulVec, sourceProjector_orthogonal]
    split
    · rename_i hv
      rw [hv]
    · rw [Matrix.zero_mulVec]
  let z := retainedLayoutState n u
  let V := P v
  have hV : Vᴴ = V := sourceExtractionProjector_hermitian axes v (RetainedMemory n)
  change V * Matrix.vecMulVec z (star z) * V = _
  calc
    _ = V * Matrix.vecMulVec z (star z) * Vᴴ := congrArg (fun A => V * Matrix.vecMulVec z (star z) * A) hV.symm
    _ = Matrix.vecMulVec (V *ᵥ z) (star (V *ᵥ z)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    _ = _ := by
      change Matrix.vecMulVec (P v *ᵥ retainedLayoutState n u) (star (P v *ᵥ retainedLayoutState n u)) = _
      rw [hAct]
      split <;> simp

private theorem cvqcPrivate13_classicalReconstruction_sum {n : ℕ} {I : Type*} [Fintype I] (axes : Fin 9 → Axis)
    (ρ : I → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    classicalReconstruction axes (∑ i, ρ i) = ∑ i, classicalReconstruction axes (ρ i) := by
  unfold classicalReconstruction
  simp only [← reportPhaseWord_average, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

private theorem cvqcPrivate13_retainedAnswerBlock_sum {n : ℕ} {I : Type*} [Fintype I] (v : Qubits 9)
    (ρ : I → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    retainedAnswerBlock v (∑ i, ρ i) = ∑ i, retainedAnswerBlock v (ρ i) := by
  have h : retainedReportDensity v (∑ i, ρ i) = ∑ i, retainedReportDensity v (ρ i) := by
    ext x y
    simp only [retainedReportDensity, Matrix.submatrix_apply, Matrix.sum_apply]
  simp only [retainedAnswerBlock, h, Matrix.mul_sum, Matrix.sum_mul]

/-- On the physical outcome-forgotten good source, reconstructing the new
answer gives the original good labelled channel, exactly and without conditioning. -/
theorem physicalRetainedGoodDensity_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (v : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    retainedAnswerBlock v (classicalReconstruction axes
        (physicalRetainedGoodDensity S κ L first B prep anchor axes decode)) =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        let lab := decodedLabel S κ L ℓ r q decode
        let u := canonicalPreparationProjector (Qubits n) axes lab *ᵥ (sourceSignedDilation B anchor *ᵥ φ r)
        let z := retainedSignedDataChart n u
        if v = preparationBits lab then retainedLayoutMatrix (Matrix.vecMulVec z (star z)) else 0 := by
  dsimp only
  simp only [physicalRetainedGoodDensity, cvqcPrivate13_classicalReconstruction_sum, cvqcPrivate13_retainedAnswerBlock_sum]
  exact Finset.sum_congr rfl fun r _ => goodSourceBranch_reconstructed axes _ v _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativePhysicalFailure


set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

theorem retainedLayoutState_bornWeight {n : ℕ} (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (retainedLayoutState n ψ) = bornWeight ψ := by
  calc
    _ = bornWeight (retainedSignedDataChart n ψ) := by
      unfold bornWeight
      exact Fintype.sum_equiv (retainedLayoutBasis n).symm _ _ (fun _ => rfl)
    _ = _ := retainedSignedDataChart_bornWeight ψ

private theorem cvqcPrivate14_retainedLayoutState_complement {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    retainedLayoutState n ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ) =
      (1 - sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)) *ᵥ
        retainedLayoutState n ψ := by
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, retainedLayoutState_projector]

/-- Native bad readout amplitude, keeping only the computational basis
sector whose binary marker is false. -/
noncomputable def physicalBadAmplitude {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) : QState (regularTagWidth n) :=
  let L := retainedDefectLayout n (preparationBits lab)
  let φ := runLayered (defectCircuit L axes) (retainedSignedDataChart n ψ)
  fun x => if x (retainedDefectWire n) then 0 else φ x

theorem physicalBadAmplitude_bornWeight {n : ℕ} (axes : Fin 9 → Axis) (lab : Str)
    (ψ : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (physicalBadAmplitude axes lab ψ) =
      bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ) := by
  let P := sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)
  have hBranch :
      (fun p => physicalBadAmplitude axes lab ψ ((retainedLayoutBasis n).symm p)) =
        (1 - P) *ᵥ retainedLayoutState n ψ := by
    have h := retainedDefectCircuit_projector axes (preparationBits lab) (retainedSignedDataChart n ψ)
      (retainedSignedDataChart_clean ψ) false
    refine Eq.trans ?_ h
    funext p
    let x := (retainedLayoutBasis n).symm p
    change (if x (retainedDefectWire n) then 0 else _) =
      if x (retainedDefectWire n) then 0 else _
    by_cases hx : x (retainedDefectWire n) = false
    · rw [show Function.update x (retainedDefectWire n) false = x by
        rw [← hx, Function.update_eq_self]]
    · have hx' := Bool.eq_true_of_not_eq_false hx
      simp [hx']
  calc
    _ = bornWeight (fun p => physicalBadAmplitude axes lab ψ ((retainedLayoutBasis n).symm p)) := by
      unfold bornWeight
      exact (Fintype.sum_equiv (retainedLayoutBasis n).symm _ _ (fun _ => rfl)).symm
    _ = bornWeight (retainedLayoutState n ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ ψ)) := by
      rw [hBranch, cvqcPrivate14_retainedLayoutState_complement]
    _ = _ := retainedLayoutState_bornWeight _

/-- Actual probability of marking a physical bad branch in one source keep,
with the key, literal ciphertext and old raw reports all integrated out. -/
noncomputable def physicalSourceFailure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) : ℝ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let input := compiledCHSHFirstState S κ L ℓ first q ψ
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
  ∑ r, bornWeight (physicalBadAmplitude axes (label r) (sourceSignedDilation B anchor *ᵥ input r))

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

private theorem cvqcPrivate14_sourceComplement_transport {k : ℕ} {I M : Type*}
    [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    (axes : Fin k → Axis) (v : Qubits k) (E : Matrix (Qubits k × (Bool × M)) I ℂ) (P : Matrix I I ℂ)
    (h : E * P = sourceExtractionProjector axes v M * E) :
    sourceExtractionComplement axes v M * E = E * (1 - P) := by
  simp only [sourceExtractionComplement, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]

/-- The failure mass of the native binary preparation measurement is
exactly the quantitative rigidity loss for the source's compiled keep question. -/
theorem physicalSourceFailure_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) :
    physicalSourceFailure S κ L first B ψ decode anchor axes =
      sourceAttemptFailure S κ L first B ψ decode anchor axes := by
  simp only [physicalSourceFailure, sourceAttemptFailure, physicalBadAmplitude_bornWeight,
    sourceExtractionBranchFailure_bornWeight]
  apply Finset.sum_congr rfl
  intro r _
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let u := compiledCHSHFirstState S κ L ℓ first q ψ r
  let lab := decodedLabel S κ L ℓ r q decode
  let I := sourceSignedDilation B anchor
  let E := sourceCanonicalChart 9 (Qubits n)
  let P := canonicalPreparationProjector (Qubits n) axes lab
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  let Q := sourceExtractionComplement axes (preparationBits lab) M
  have hC : Q * E = E * (1 - P) := cvqcPrivate14_sourceComplement_transport axes (preparationBits lab) E P
    (sourceCanonicalChart_preparation axes lab)
  change bornWeight ((1 - P) *ᵥ (I *ᵥ u)) = bornWeight (Q *ᵥ ((E * I) *ᵥ u))
  calc
    _ = bornWeight (E *ᵥ ((1 - P) *ᵥ (I *ᵥ u))) :=
      (bornWeight_isometry E (sourceCanonicalChart_isometry 9 (Qubits n)) _).symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec (I *ᵥ u) E (1 - P), ← hC, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec u E I]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagReferenceEffect


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Bell tags commute with placement on a larger register, including the
literal order of both reported bits on each edge. -/
theorem rspTagNativeStep_embed {n m : ℕ} (e : Fin n ↪ Fin m) (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    rspTagNativeStep r (ports.trans e) =
      ⟨[], Steane.embedCircuit e (rspTagNativeStep r ports).circ, (rspTagNativeStep r ports).outW.map e⟩ := by
  have hWord (j : RSPTagEdge r) : (rspTagNativeWord r ports j).map (Steane.embedInstr e) =
      rspTagNativeWord r (ports.trans e) j := by
    unfold rspTagNativeWord pairBellWord
    rfl
  have hCircuit : (rspTagNativeStep r (ports.trans e)).circ =
      Steane.embedCircuit e (rspTagNativeStep r ports).circ := by
    have hMapped (word : List (Instr n)) :
        word.map (List.map (Steane.embedInstr e) ∘ fun g => [g]) =
          (word.map (Steane.embedInstr e)).map (fun g => [g]) := by
      rw [List.map_map]
      rfl
    simp only [rspTagNativeStep, Steane.embedCircuit, singletonLayers, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_map]
    rw [hMapped]
    simp only [List.map_flatMap, hWord]
  have hReadout : (rspTagNativeStep r (ports.trans e)).outW = (rspTagNativeStep r ports).outW.map e := by
    simp only [rspTagNativeStep, List.map_ofFn]
    rfl
  exact congrArg₂ (RoundStep.mk []) hCircuit hReadout

/-- Relate the Bell effect on the complete prover register to the effect on
the chosen reference wires, with every spectator coordinate summed out. -/
theorem rspTagNativeStep_effect_slice {n m : ℕ} (e : Fin n ↪ Fin m)
    (ports : (RSPTagEdge r × Bool) ↪ Fin n) (log : RSPAttemptLog) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (quad (nativeRoundEffect (rspTagNativeStep r (ports.trans e)) [] (rspTagReplyAccepted r log)) ψ).re =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        (quad (nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log))
          (fun u => ψ (split.symm (u, s)))).re := by
  dsimp only
  rw [rspTagNativeStep_embed]
  exact nativeRoundEffect_embedded e _ _ _ ψ

variable (r)

/-- Coordinates of the nine kept qubits at each chronological tag vertex. -/
def rspTagReferenceOrder : (RSPTagVertex r × Fin 9) ≃ Fin (r * r * 9) :=
  (Equiv.prodCongr (rspTagVertexOrder r) (Equiv.refl _)).trans finProdFinEquiv

def rspTagReferencePorts : (RSPTagEdge r × Bool) ↪ Fin (r * r * 9) :=
  ((rspTagPort r).toEmbedding.trans
    (Function.Embedding.prodMap (Function.Embedding.refl _) ⟨Fin.succ, Fin.succ_injective _⟩)).trans
      (rspTagReferenceOrder r).toEmbedding

def rspTagReferenceBank {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N) :
    Fin (r * r * 9) ↪ Fin n :=
  ((rspTagReferenceOrder r).symm.toEmbedding.trans
    (Function.Embedding.prodMap kept (Function.Embedding.refl _))).trans bank

theorem rspTagReferenceBank_at {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N)
    (v : RSPTagVertex r) (j : Fin 9) :
    rspTagReferenceBank r bank kept (rspTagReferenceOrder r (v, j)) = bank (kept v, j) := by
  simp only [rspTagReferenceBank, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

theorem rspTagReferencePorts_placement {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (kept : RSPTagVertex r ↪ Fin N) :
    (rspTagReferencePorts r).trans (rspTagReferenceBank r bank kept) = rspTagIncidenceWire r bank kept := by
  apply Function.Embedding.ext
  intro p
  change rspTagReferenceBank r bank kept
    (rspTagReferenceOrder r ((rspTagPort r p).1, (rspTagPort r p).2.succ)) = _
  rw [rspTagReferenceBank_at]
  rfl

/-- The acceptance effect acts on the chronological reference product only,
with actual decoded labels supplied by the original log. -/
def rspRetainedTagEffect (log : RSPAttemptLog) : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ :=
  nativeRoundEffect (rspTagNativeStep r (rspTagReferencePorts r)) [] (rspTagReplyAccepted r log)

theorem rspRetainedTagEffect_bounded (log : RSPAttemptLog) :
    IndependentEnsembleHybrid.IsEffect (rspRetainedTagEffect r log) :=
  nativeRoundEffect_bounded _ _ _

theorem rspStaticTagEffect_eq_reference_slices {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (ψ : QState n) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let e := rspTagReferenceBank r bank keep
    let split := wireSubsetBasisEquiv e
    (quad (rspStaticTagEffect log hKeep hb hn bank) ψ).re =
      ∑ s : {j : Fin n // j ∉ Set.range e} → Bool,
        (quad (rspRetainedTagEffect r log) (fun u => ψ (split.symm (u, s)))).re := by
  dsimp only
  unfold rspStaticTagEffect rspRetainedTagEffect
  rw [← rspTagReferencePorts_placement r bank (rspTagChosenAttempts r log hKeep hb hn)]
  exact rspTagNativeStep_effect_slice _ _ _ ψ

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSourceDecomposition


set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev RetainedDensity (n : ℕ) := Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ

abbrev RetainedLabelBlocks (n : ℕ) := Qubits 9 →
  Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ

/-- Sum the classical answer and undo the bookkeeping change of matrix basis. -/
noncomputable def forgetRetainedLabel (n : ℕ) : RetainedLabelBlocks n →ₗ[ℝ] RetainedDensity n where
  toFun X := (∑ v, X v).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)
  map_add' X Y := by
    ext a b
    simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [← Finset.smul_sum]

private theorem cvqcPrivate16_classicalReconstruction_as_average {n : ℕ} (axes : Fin 9 → Axis)
    (ρ : RetainedDensity n) :
    classicalReconstruction axes ρ =
      ((1 / 2 : ℝ)^9) • ∑ r : Qubits 9, nativeWordChannel (reportPhaseWord (retainedLabelLayout n).report r)
        (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) :=
  (reportPhaseWord_average _ _).symm

/-- The native reconstruction with the answer dephased and separated from
the retained memory. Its exact outcome blocks have the same indexing as the old answer. -/
noncomputable def measureRetainedLabel (n : ℕ) (axes : Fin 9 → Axis) :
    RetainedDensity n →ₗ[ℝ] RetainedLabelBlocks n where
  toFun X v := retainedAnswerBlock v (classicalReconstruction axes X)
  map_add' X Y := by
    funext v
    have h : classicalReconstruction axes (X + Y) =
        classicalReconstruction axes X + classicalReconstruction axes Y := by
      simp only [cvqcPrivate16_classicalReconstruction_as_average, map_add, Finset.sum_add_distrib, smul_add]
    have hSlice (A B : RetainedDensity n) : retainedReportDensity v (A + B) =
        retainedReportDensity v A + retainedReportDensity v B := rfl
    simp only [Pi.add_apply, h, retainedAnswerBlock, hSlice, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    funext v
    have h : classicalReconstruction axes (c • X) = c • classicalReconstruction axes X := by
      simp only [cvqcPrivate16_classicalReconstruction_as_average, map_smul, ← Finset.smul_sum, smul_comm c]
    have hSlice (A : RetainedDensity n) : retainedReportDensity v (c • A) = c • retainedReportDensity v A := rfl
    simp only [RingHom.id_apply, Pi.smul_apply, h, retainedAnswerBlock, hSlice, Matrix.mul_smul, Matrix.smul_mul]

abbrev SourceRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) :=
  CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length

def oldSourceLabel {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) : Str :=
  decodedLabel S κ L (Question.frameWidth 9) r ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) decode

noncomputable def sourceSignedRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (r : SourceRecord S κ L first) : MinusBasis 9 (Qubits n) → ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  sourceSignedDilation B anchor *ᵥ compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n)) r

/-- Real and good components of the same decoded branch. All private
encryption coins and raw quantum reports remain part of the branch index. -/
noncomputable def retainedSourceRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) :
    QState (regularTagWidth n) :=
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  retainedSignedDataChart n (if good then
    canonicalPreparationProjector (Qubits n) axes (oldSourceLabel S κ L first axes decode r) *ᵥ u else u)

noncomputable def nativeLabelledSource {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) : RetainedLabelBlocks n :=
  fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let ψ := retainedSourceRecord S κ L first B prep anchor axes decode good r
      retainedLayoutMatrix (Matrix.vecMulVec ψ (star ψ))
    else 0

theorem forget_nativeLabelledSource {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) :
    forgetRetainedLabel n (nativeLabelledSource S κ L first B prep anchor axes decode good) =
      if good then physicalRetainedGoodDensity S κ L first B prep anchor axes decode
      else physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes) := by
  classical
  ext x y
  change ((∑ v, nativeLabelledSource S κ L first B prep anchor axes decode good v) _ _) = _
  simp only [nativeLabelledSource, Matrix.sum_apply]
  rw [Finset.sum_comm]
  have hOne (r : SourceRecord S κ L first) :
      (∑ v : Qubits 9, (if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
          retainedLayoutMatrix (Matrix.vecMulVec
            (retainedSourceRecord S κ L first B prep anchor axes decode good r)
            (star (retainedSourceRecord S κ L first B prep anchor axes decode good r))) else 0)
          (retainedLayoutBasis n x) (retainedLayoutBasis n y)) =
        Matrix.vecMulVec
          (retainedSourceRecord S κ L first B prep anchor axes decode good r)
          (star (retainedSourceRecord S κ L first B prep anchor axes decode good r)) x y := by
    let ψ := retainedSourceRecord S κ L first B prep anchor axes decode good r
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    have he (v : Qubits 9) : (if v = label then retainedLayoutMatrix ρ else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y) = (if v = label then ρ x y else 0) := by
      by_cases h : v = label <;> simp [h, retainedLayoutMatrix]
    change (∑ v : Qubits 9, (if v = label then retainedLayoutMatrix ρ else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y)) = ρ x y
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hOne]
  cases good <;>
    simp only [retainedSourceRecord, sourceSignedRecord, oldSourceLabel, physicalRetainedGoodDensity,
      physicalRetainedSourceDensity, Matrix.sum_apply, if_true, Bool.false_eq_true, if_false]

theorem measureRetainedLabel_ideal_branch {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : RetainedCleanDensity ρ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    measureRetainedLabel n axes (nativeDephaseTwirl ρ) v =
      P * dephaseDepolarizedSource (retainedLayoutMatrix ρ) * P := by
  change retainedAnswerBlock v (classicalReconstruction axes (nativeDephaseTwirl ρ)) = _
  rw [classicalReconstruction_branch axes v _ (nativeDephaseTwirl_clean ρ hρ)]
  exact congrArg (fun M => sourceExtractionProjector axes v (RetainedMemory n) * M *
    sourceExtractionProjector axes v (RetainedMemory n)) (nativeDephaseTwirl_eq_ideal ρ)

/-- The source defect is exactly the preparation projection defect and the
outcome-forgotten hiding residual, on the physical labelled source. -/
theorem nativeSourceDefect_decomposition {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (reference : Question 9) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let G := nativeLabelledSource S κ L first B prep anchor axes decode true
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let requestedDensity := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    let alternate (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let projected (i : Fin 19) := physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl refDensity) =
      ((R - G) - J (forgetRetainedLabel n (R - G)) + J (∑ i, T i (alternate i - projected i))) +
      J ((requestedDensity - refDensity) + ∑ i, T i (refDensity - alternate i)) := by
  dsimp only
  have hGood : measureRetainedLabel n axes (forgetRetainedLabel n
      (nativeLabelledSource S κ L first B prep anchor axes decode true)) =
        nativeLabelledSource S κ L first B prep anchor axes decode true := by
    rw [forget_nativeLabelledSource, if_pos rfl]
    funext v
    change retainedAnswerBlock v (classicalReconstruction axes
      (physicalRetainedGoodDensity S κ L first B prep anchor axes decode)) = _
    simpa only [nativeLabelledSource, retainedSourceRecord, sourceSignedRecord, oldSourceLabel, if_true] using
      physicalRetainedGoodDensity_reconstructed S κ L first B prep anchor axes decode v
  have hReal := forget_nativeLabelledSource S κ L first B prep anchor axes decode false
  simp only [if_false, Bool.false_eq_true] at hReal
  have h := source_defect_decomposition_at (forgetRetainedLabel n) (measureRetainedLabel n axes)
    (fun i : Fin 19 => sourceTwirlTerm (nativeTwirlGenerator n) i.val)
    (nativeLabelledSource S κ L first B prep anchor axes decode false)
    (nativeLabelledSource S κ L first B prep anchor axes decode true)
    (physicalRetainedSourceDensity S κ L first B prep anchor reference) _
    (physicalRetainedForcedDensity S κ L first B prep anchor)
    (fun i => physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode) hGood
    (nativeSourceTwirl_telescopes (physicalRetainedSourceDensity S κ L first B prep anchor reference))
    (fun i => physicalRetainedForcedGoodDensity_twirlTerm_zero S κ L first B prep anchor i decode)
  rw [hReal] at h
  exact h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSourceEffects


set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The Kraus operator for one literal first-response record, with the
public-report projection and the two fresh coin factors included. -/
noncomputable def compiledFirstOperator {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (q : Str) (r : CompiledCHSHRecord S κ L width first.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let keys := S.gen κ L (List.ofFn r.1)
  let ct := S.enc κ keys.1 q (List.ofFn r.2.1)
  let c := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹
  let D := Matrix.diagonal (fun x : Qubits n =>
    if ∀ j : Fin first.outW.length, x (first.outW.get j) = r.2.2 j then (1 : ℂ) else 0)
  (Real.sqrt c : ℂ) • (D * first.responseMatrix (tup [keys.2, ct]))

theorem compiledFirstOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (q : Str) (r : CompiledCHSHRecord S κ L width first.outW.length) (ψ : QState n) :
    compiledFirstOperator S κ L width first q r *ᵥ ψ = compiledCHSHFirstState S κ L width first q ψ r := by
  rcases r with ⟨g, e, a⟩
  simp only [compiledFirstOperator, compiledCHSHFirstState, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    RoundStep.responseMatrix_mulVec]
  congr 1
  funext x
  simp only [Matrix.mulVec_diagonal, project]
  split <;> simp

/-- Expectation on an unnormalized input, evaluated directly on amplitudes. -/
noncomputable def sourceEffectValue {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) : ℝ :=
  (E * Matrix.vecMulVec ψ (star ψ)).trace.re

theorem sourceEffectValue_quadratic {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue E ψ = (∑ x, star (ψ x) * (E *ᵥ ψ) x).re := by
  simp only [sourceEffectValue, Matrix.mul_vecMulVec, Matrix.trace, Matrix.diag_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  apply congrArg Complex.re
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem cvqcPrivate17_sourceEffectValue_sum {n : ℕ} {I : Type*} [Fintype I]
    (E : I → Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (∑ i, E i) ψ = ∑ i, sourceEffectValue (E i) ψ := by
  simp only [sourceEffectValue, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem cvqcPrivate17_sourceEffectValue_realSmul {n : ℕ}
    (c : ℝ) (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue ((c : ℂ) • E) ψ = c * sourceEffectValue E ψ := by
  simp [sourceEffectValue, Matrix.trace_smul, Complex.mul_re]

private theorem cvqcPrivate17_firstEffect_composed {n : ℕ} (E K : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (Kᴴ * E * K) ψ = sourceEffectValue E (K *ᵥ ψ) := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  unfold sourceEffectValue
  apply congrArg Complex.re
  change (Kᴴ * E * K * ρ).trace = _
  rw [show Kᴴ * E * K * ρ = Kᴴ * (E * K * ρ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show E * K * ρ * Kᴴ = E * (K * ρ * Kᴴ) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

noncomputable def trialEffect {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) : Matrix (Qubits n) (Qubits n) ℂ :=
  let q := T.first.fixedCode width
  ∑ r : CompiledCHSHRecord S κ L q.length first.outW.length,
    let K := compiledFirstOperator S κ L q.length first q r
    let label := decodedLabel S κ L q.length r q decode
    Kᴴ * B.responseEffect T.second.code (T.acceptsReport label) * K

private theorem cvqcPrivate17_trialEffect_value {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    sourceEffectValue (trialEffect T S κ L width first B decode) ψ = (T.questionSet width decode).testScore S κ L first B ψ := by
  rw [fixedTrial_score_records]
  simp only [trialEffect, cvqcPrivate17_sourceEffectValue_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cvqcPrivate17_firstEffect_composed, compiledFirstOperator_mulVec]
  exact B.responseEffect_trace _ _ _

/-- An ordinary finite effect for the actual native sampled win
probability, including the bounded dyadic input question sampler. -/
noncomputable def sampledSourceWinEffect {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) : Matrix (Qubits n) (Qubits n) ℂ :=
  (Complex.ofReal (((2 : ℝ) ^ bits)⁻¹)) •
    ∑ r : Qubits bits, trialEffect (sourceTrial (sampleSourceCoins bits r)) S κ L (Question.frameWidth 9) first B decode

theorem sampledSourceWinEffect_value {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ =
      sampledCliffordScore S κ L bits first B ψ decode := by
  simp only [sampledSourceWinEffect, sampledCliffordScore, cvqcPrivate17_sourceEffectValue_realSmul,
    cvqcPrivate17_sourceEffectValue_sum, cvqcPrivate17_trialEffect_value]

theorem sampledSourceWinEffect_bounds {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (ψ : QState n) :
    0 ≤ sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ ∧
      sourceEffectValue (sampledSourceWinEffect S κ L bits first B decode) ψ ≤ bornWeight ψ := by
  rw [sampledSourceWinEffect_value]
  unfold sampledCliffordScore
  have hTerm (u : Qubits bits) :=
    ((sourceTrial (sampleSourceCoins bits u)).questionSet (Question.frameWidth 9) decode).testScore_bounds
      S κ L first B ψ
  have hWeight : 0 ≤ ((2 : ℝ) ^ bits)⁻¹ := by positivity
  refine ⟨mul_nonneg hWeight (Finset.sum_nonneg fun u _ => (hTerm u).1), ?_⟩
  calc
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ * ∑ _u : Qubits bits, bornWeight ψ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => (hTerm u).2) hWeight
    _ = _ := by simp [Qubits, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow]

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

private noncomputable def cvqcPrivate17_keptBadKraus {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length) :
    Matrix (ChartOutput 9 (MinusBasis 9 (Qubits n))) (Qubits n) ℂ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let lab := decodedLabel S κ L ℓ r q decode
  sourceExtractionComplement axes (preparationBits lab) (ChartWord 9 × MinusBasis 9 (Qubits n)) *
    sourcePreparationIsometry B anchor * compiledFirstOperator S κ L ℓ first q r

/-- The ordinary finite effect that records the physical bad marker on
a kept attempt, after sampling the fresh key and encryption coins. -/
noncomputable def physicalSourceBadEffect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
    let K := cvqcPrivate17_keptBadKraus S κ L first B decode anchor axes r
    Kᴴ * K

private theorem cvqcPrivate17_sourceEffectValue_gram {n : ℕ} {A : Type*} [Fintype A]
    (K : Matrix A (Qubits n) ℂ) (ψ : QState n) :
    sourceEffectValue (Kᴴ * K) ψ = bornWeight (K *ᵥ ψ) := by
  unfold sourceEffectValue
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Kᴴ, ← refMass, refMass_ket]
  rfl

theorem physicalSourceBadEffect_value {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ =
      physicalSourceFailure S κ L first B ψ decode anchor axes := by
  rw [physicalSourceFailure_eq]
  simp only [physicalSourceBadEffect, cvqcPrivate17_sourceEffectValue_sum, cvqcPrivate17_sourceEffectValue_gram, sourceAttemptFailure,
    sourceExtractionBranchFailure_bornWeight, cvqcPrivate17_keptBadKraus, ← Matrix.mulVec_mulVec, compiledFirstOperator_mulVec]

theorem physicalSourceBadEffect_bounds {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    0 ≤ sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ ∧
      sourceEffectValue (physicalSourceBadEffect S κ L first B decode anchor axes) ψ ≤ bornWeight ψ := by
  rw [physicalSourceBadEffect_value]
  unfold physicalSourceFailure
  constructor
  · exact Finset.sum_nonneg fun _ _ => by unfold bornWeight; positivity
  · let ℓ := Question.frameWidth 9
    let q := (preparationQuestion 9 axes).fixedCode ℓ
    let input := compiledCHSHFirstState S κ L ℓ first q ψ
    let lab (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
    have hTerm (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :
        bornWeight (physicalBadAmplitude axes (lab r) (sourceSignedDilation B anchor *ᵥ input r)) ≤
          bornWeight (input r) := by
      unfold physicalBadAmplitude
      let u := sourceSignedDilation B anchor *ᵥ input r
      let z := retainedSignedDataChart n u
      let c := defectCircuit (retainedDefectLayout n (preparationBits (lab r))) axes
      calc
        _ ≤ bornWeight (runLayered c z) := by
          unfold bornWeight
          apply Finset.sum_le_sum
          intro x _
          by_cases h : x (retainedDefectWire n) = true <;> simp [h, c, z, u]
        _ = bornWeight z := runLayered_preserves_born_weight c z
        _ = bornWeight u := retainedSignedDataChart_bornWeight u
        _ = _ := bornWeight_isometry _ (sourceSignedDilation_isometry B anchor) _
    exact (Finset.sum_le_sum fun r _ => hTerm r).trans_eq (compiledCHSHFirstState_sum S κ L ℓ first q ψ)

end QSampVerif.HNTest.NativeLabel

end


