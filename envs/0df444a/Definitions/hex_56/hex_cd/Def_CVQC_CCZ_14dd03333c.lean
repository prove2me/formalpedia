-- Prove2me | Definitions.hex_56.hex_cd.Def_CVQC_CCZ_14dd03333c
-- name    : CVQC_CCZ_14dd03333c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:39:56.904677+00:00
-- url     : https://prove2.me/theorems/56cda3ad-7f96-5158-b515-5f8a94452ced
-- title:
--   CCZ Native Original Node Pauli History
-- statement:
--   - **CCZ Native Original Node Pauli History.** The literal original raw node word split at its encoder, fourteen uses, syndrome, inverse, and eleven Bell answers.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodePauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePauliHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePauliHistory.lean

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

import Definitions.hex_53.hex_20.Def_CVQC_CCZ_4271e85b3a
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_1e.hex_eb.Def_CVQC_CCZ_a9dfc1fe8e



set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Use := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The literal original raw node word split at its encoder, fourteen
uses, syndrome, inverse, and eleven Bell answers. -/
def originalCCZNodeRawSplit (P : Prover) (start : ℕ) :
    Path P start Rounds ≃
      (((Path P start 1 × Path P (start+1) Use) × Path P (start+141) 1) ×
        Path P (start+142) 1) × Path P (start+143) 11 :=
  let regroup := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _))
  let tail := (Equiv.refl _).prodCongr (appendPathEquiv P (start+142) 1 11) |>.trans
    (appendPathEquiv P (start+141) 1 12)
  let use := (Equiv.refl _).prodCongr tail |>.trans (appendPathEquiv P (start+1) Use 13)
  (regroup.trans (((Equiv.refl _).prodCongr use).trans (appendPathEquiv P start 1 153))).symm

theorem originalCCZNodeRawSplit_symm_apply (P : Prover) (start : ℕ) (first : Path P start 1)
    (uses : Path P (start+1) Use) (syn : Path P (start+141) 1) (inv : Path P (start+142) 1)
    (bell : Path P (start+143) 11) :
    (originalCCZNodeRawSplit P start).symm ((((first,uses),syn),inv),bell) =
      appendPath P start 1 153 first (appendPath P (start+1) Use 13 uses
        (appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell))) := by
  change appendPathEquiv P start 1 153 (first,appendPathEquiv P (start+1) Use 13
    (uses,appendPathEquiv P (start+141) 1 12 (syn,appendPathEquiv P (start+142) 1 11 (inv,bell)))) = _
  simp only [appendPathEquiv_apply]

def originalSingleReply (P : Prover) (start : ℕ) :
    Path P start 1 ≃ Qubits (nativePacketProverStep P start).outW.length :=
  (nativePacketProverPathArray P start 1).trans
    (Equiv.piUnique fun i : Fin 1 => Qubits (nativePacketProverStep P (start+i.val)).outW.length)

theorem originalSingleReply_records (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start 1) (prior : Transcript) :
    adaptiveRecords P next start 1 a prior =
      [(P.steps[start]?,next prior,List.ofFn (originalSingleReply P start a))] := by
  obtain ⟨x,tail⟩ := a
  have h := nativePacketProverPathArray_replies P start 1 (x,tail) next prior
  change [reply P.steps[start]? x] = List.ofFn _ at h
  have he : reply P.steps[start]? x = List.ofFn (originalSingleReply P start (x,tail)) := by
    apply congrArg (fun r : List Str => r.getD 0 []) at h
    change reply P.steps[start]? x = List.ofFn ((nativePacketProverPathArray P start 1) (x,tail) (default : Fin 1))
    rw [Fin.default_eq_zero]
    simpa only [List.ofFn_succ,List.ofFn_zero,List.getD_cons_zero] using h
  change [(P.steps[start]?,next prior,reply P.steps[start]? x)] = _
  rw [he]

/-- The full adaptive reference history has exactly the original raw
and Pauli labels, retaining the literal variable output width of the
prover at every answer. -/
abbrev OriginalCCZNodeAdaptiveHistory (v : ℕ) (P : Prover) (start : ℕ) :=
  (Qubits (nativePacketProverStep P start).outW.length ×
    NativePacketPauliHistory (nativeUseLayerGroupWidth v) (fun k => nativePacketProverStep P (start+1+k)) Use) ×
    (Qubits (nativePacketProverStep P (start+141)).outW.length ×
      (Syn v × Syn v) × Qubits (nativePacketProverStep P (start+142)).outW.length ×
      NativePacketPauliHistory (fun _ => BellWidth v) (fun k => nativePacketProverStep P (start+143+k)) 11)

/-- Pair the original 154 raw replies with precisely their measured
Pauli tapes, and reindex by the same adaptive history measured in the
normalized first-high and continuation charges. -/
noncomputable def originalCCZNodeAdaptiveHistoryEquiv (v : ℕ) (P : Prover) (start : ℕ) :
    Path P start Rounds × FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use ×
      (Syn v × Syn v) × OriginalDecoderPauliTape v ≃ OriginalCCZNodeAdaptiveHistory v P start :=
  let e := originalCCZNodeRawSplit P start
  let use := nativePacketProverPauliPathEquiv P (nativeUseLayerGroupWidth v) (start+1) Use
  let bell := nativePacketProverPauliPathEquiv P (fun _ => BellWidth v) (start+143) 11
  let M := Equiv.prodCongr (originalSingleReply P start) use
  let N := Equiv.prodCongr (originalSingleReply P (start+141))
    (Equiv.prodCongr (Equiv.refl (Syn v × Syn v)) (Equiv.prodCongr (originalSingleReply P (start+142)) bell))
  let reindex :
      ((((Path P start 1 × Path P (start+1) Use) × Path P (start+141) 1) ×
        Path P (start+142) 1) × Path P (start+143) 11) ×
        (FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use × (Syn v × Syn v) × OriginalDecoderPauliTape v) ≃
      (Path P start 1 × (Path P (start+1) Use × FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use)) ×
        (Path P (start+141) 1 × (Syn v × Syn v) × Path P (start+142) 1 ×
          (Path P (start+143) 11 × OriginalDecoderPauliTape v)) := {
    toFun x := ((x.1.1.1.1.1,(x.1.1.1.1.2,x.2.1)), x.1.1.1.2,x.2.2.1,x.1.1.2,x.1.2,x.2.2.2)
    invFun x := (((((x.1.1,x.1.2.1),x.2.1),x.2.2.2.1),x.2.2.2.2.1),x.1.2.2,x.2.2.1,x.2.2.2.2.2)
    left_inv := by rintro ⟨⟨⟨⟨⟨a,u⟩,s⟩,i⟩,b⟩,q,t,d⟩; rfl
    right_inv := by rintro ⟨⟨a,u,q⟩,s,t,i,b,d⟩; rfl }
  (e.prodCongr (Equiv.refl _)).trans (reindex.trans (M.prodCongr N))

/-- The reference reindexing uses each exact original scheduled raw block. -/
theorem originalCCZNodeAdaptiveHistoryEquiv_apply_split
    (v : ℕ) (P : Prover) (start : ℕ) (first : Path P start 1) (a : Path P (start+1) Use)
    (syn : Path P (start+141) 1) (inv : Path P (start+142) 1) (bell : Path P (start+143) 11)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :
    let all := (originalCCZNodeRawSplit P start).symm ((((first,a),syn),inv),bell)
    originalCCZNodeAdaptiveHistoryEquiv v P start (all,q,s,d) =
      ((originalSingleReply P start first,nativePacketProverPauliPathEquiv P
        (nativeUseLayerGroupWidth v) (start+1) Use (a,q)),originalSingleReply P (start+141) syn,s,
        originalSingleReply P (start+142) inv,
        nativePacketProverPauliPathEquiv P (fun _ => BellWidth v) (start+143) 11 (bell,d)) := by
  intro all
  unfold originalCCZNodeAdaptiveHistoryEquiv
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
  rfl

/-- An original strict Bell refinement includes the final nonempty
native reply. Thus the attacker has every scheduled original step in
this block whenever a positive refinement is present. -/
theorem originalCCZNodePath_complete_of_bell {v : ℕ} (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start Rounds) (prior : Transcript) (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (bell : Fin 11 → BellLabel)
    (z : OriginalDecoderLabelOutcomes π cap
      (originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start Rounds a prior) 143) bell) :
    start+Rounds ≤ P.steps.length := by
  let F := NativePacketPathFields.adaptive P next start Rounds a prior
  have hw := originalDecoderLabelOutcomes_width π cap (originalNodeFieldSuffix F 143) bell z (10 : Fin 11)
  have hz : 2*(3*7^v) ≤ ((List.ofFn (F.raw 153)).take cap).length := hw
  have hSize : 2*(3*7^v) ≤ (F.step 153).outW.length := by
    exact hz.trans (by rw [List.length_take,List.length_ofFn]; exact min_le_right _ _)
  have hStep := NativePacketPathFields.adaptive_step P next start Rounds a prior 153 (by decide)
  change F.step 153 = _ at hStep
  by_contra! hShort
  change P.steps.length < start+154 at hShort
  have hBad : P.steps[start+153]? = none := List.getElem?_eq_none (by omega)
  rw [hStep,hBad] at hSize
  simp only [Option.getD_none,List.length_nil] at hSize
  exact (not_le_of_gt (by positivity : 0 < 2*(3*7^v))) hSize

end QSampVerif.TriorthogonalCCZ


