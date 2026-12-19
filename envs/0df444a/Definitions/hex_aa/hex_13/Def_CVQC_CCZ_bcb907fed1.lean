-- Prove2me | Definitions.hex_aa.hex_13.Def_CVQC_CCZ_bcb907fed1
-- name    : CVQC_CCZ_bcb907fed1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:07:47.224676+00:00
-- url     : https://prove2.me/theorems/aa13ce5f-3431-514c-8dc8-e8c3eddefe39
-- title:
--   CCZ Native Original Literal Density
-- statement:
--   - **CCZ Native Original Literal Density.** One compatible original clear row on the same terminal packet chart as the fully loaded use history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLiteralDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralDensity.lean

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

import Definitions.hex_18.hex_c2.Def_CVQC_CCZ_e051fc5bf1
import Definitions.hex_41.hex_8f.Def_CVQC_Authentication_b07e5253ce



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9100
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev TerminalPad (v : ℕ) :=
  (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → UseDiscardedPads (Report v × Report v))

private theorem originalLiteralLayer_raw {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) :
    let raw := nativeCCZOriginalLayerRaw v cap F
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    path.select k (path.raw k) = nativeUseLayerOriginalRawAt v split tracks π raw b k := by
  intro raw path
  change nativeCCZOriginalLayerSelector v cap k (F.raw k) = _
  by_cases hk : k < Cuts
  · exact (nativeCCZOriginalLayerRaw_at cap F π split tracks b ⟨k,hk⟩).symm
  · have hSel : nativeCCZOriginalLayerSelector v cap k (F.raw k) = 0 := dif_neg hk
    have hRaw : nativeUseLayerOriginalRawAt v split tracks π raw b k = 0 := dif_neg hk
    exact hSel.trans hRaw.symm

private theorem originalLiteralLayer_accept {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord)
    (hWidth : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length) (k : ℕ) :
    let raw := nativeCCZOriginalLayerRaw v cap F
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    ∀ r, path.accept k = nativeUseLayerOriginalAcceptAt v split tracks π raw b k r := by
  intro raw path r
  change (if nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length then
    nativeUseLayerOriginalAcceptAt v split tracks π raw b k (nativeCCZOriginalLayerSelector v cap k (F.raw k))
    else ∅) = _
  by_cases hk : k < Cuts
  · rw [if_pos (hWidth ⟨k,hk⟩)]
    apply Finset.ext
    intro w
    let j : Fin Cuts := ⟨k,hk⟩
    exact (nativeUseLayerOriginalAcceptAt_mem_group v split tracks π raw b j _ w).trans
      (nativeUseLayerOriginalAcceptAt_mem_group v split tracks π raw b j r w).symm
  · simp only [nativeUseLayerOriginalAcceptAt,dif_neg hk,ite_self]

/-- One compatible original clear row on the same terminal packet
chart as the fully loaded use history. -/
noncomputable def nativeCCZOriginalLiteralClearRow {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tracks π raw b) (nativeUseLayerOriginalAcceptAt v split tracks π raw b) 0 Cuts)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) :
    NativeUseLayerRegister v split tracks (physicalReadPathEnd 0 Cuts) Ref → ℂ :=
  loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tracks k Ref)
    (nativeUseLayerDecodedPrepareAt v split tracks π b)
    (nativeUseLayerOriginalRawAt v split tracks π raw b) (nativeUseLayerOriginalAcceptAt v split tracks π raw b)
    0 Cuts q y ψ

/-- The actual arbitrary native fourteen-use density is the sum of the
exact compatible clear rows under its original physical ciphertext
operator. Both remaining key banks stay available to the later
syndrome and decoder. -/
theorem nativeCCZOriginalLiteralLayer_density {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord)
    (cap : ℕ) (F : NativePacketPathFields ambient)
    (hWidth : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length)
    (G : Matrix (Qubits ambient) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) (s : TerminalPad v) :
    let m := nativeUseLayerGroupWidth v
    let C := fun k => NativeUseLayerRegister v split tracks k Ref
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let raw := nativeCCZOriginalLayerRaw v cap F
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let R := nativeUseLayerOriginalRawAt v split tracks π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tracks π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    let pad (p : Fin 14 → OriginalUsePads v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    (Fintype.card (Masks v) : ℂ)⁻¹ • ∑ q : Masks v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 Cuts q
        (amplitudeDensity (G *ᵥ (pad (E.symm (q,s)) 0 *ᵥ ψ))) =
      ∑ q : Masks v,
        let G' := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G *
          terminal (physicalReadPathEnd 0 Cuts)
        ∑ y : FutureUseOutcomes m R A 0 Cuts,
          amplitudeDensity (G' *ᵥ nativeCCZOriginalLiteralClearRow π split tracks raw b q y ψ) := by
  intro m C path raw E W R A terminal pad
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tracks π b
  calc
    _ = nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
          U (fun k => (W k)ᴴ) terminal 0 Cuts G ψ :=
      nativeCCZOriginalLayer_densityAt π split tracks b path G ψ s
    _ = _ := ?_
  rw [path.directTwirledSuffix_complete_histories (C := C) W]
  unfold nativeCCZOriginalLiteralClearRow
  apply Finset.sum_congr rfl
  intro q _
  let outer := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G *
    terminal (physicalReadPathEnd 0 Cuts)
  let literalRaw (k : ℕ) := path.select k (path.raw k)
  let literalAccept (k : ℕ) (_ : NativeMeasuredWord (m k)) := path.accept k
  have hRaw : literalRaw = R := funext (originalLiteralLayer_raw cap F π split tracks b)
  have hAccept : literalAccept = A := funext fun k => funext (originalLiteralLayer_accept cap F π split tracks b hWidth k)
  let D (r : ∀ k, NativeMeasuredWord (m k)) (a : ∀ k, NativeMeasuredWord (m k) → Finset (NativeMeasuredWord (m k))) :=
    ∑ y : FutureUseOutcomes m r a 0 Cuts,
      amplitudeDensity (outer *ᵥ loadedSuffixPlain m C U r a 0 Cuts q y ψ)
  change (∑ y : FutureUseOutcomes m literalRaw literalAccept 0 Cuts,
    amplitudeDensity (path.fixedDirectPauliOperator (C := C) W 0 Cuts q G *ᵥ
      (terminal (physicalReadPathEnd 0 Cuts) *ᵥ
        loadedSuffixPlain m C U literalRaw literalAccept 0 Cuts q y ψ))) = D R A
  calc
    _ = D literalRaw literalAccept := by
      apply Finset.sum_congr rfl
      intro y _
      exact congrArg amplitudeDensity (Matrix.mulVec_mulVec _ _ _)
    _ = D R A := congrArg₂ D hRaw hAccept

/-- The exact original-use average can be taken inside the subsequent
linear ciphertext continuation. In the original node this is its
guarded syndrome and decoder suffix. -/
theorem nativeCCZOriginalLiteralLayer_density_map {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord)
    (cap : ℕ) (F : NativePacketPathFields ambient)
    (hWidth : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length)
    (G : Matrix (Qubits ambient) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) (s : TerminalPad v)
    (Tail : Matrix (Qubits ambient) (Qubits ambient) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let m := nativeUseLayerGroupWidth v
    let C := fun k => NativeUseLayerRegister v split tracks k Ref
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let raw := nativeCCZOriginalLayerRaw v cap F
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let R := nativeUseLayerOriginalRawAt v split tracks π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tracks π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    let pad (p : Fin 14 → OriginalUsePads v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    (Fintype.card (Masks v) : ℂ)⁻¹ • ∑ q : Masks v,
      Tail (nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 Cuts q
        (amplitudeDensity (G *ᵥ (pad (E.symm (q,s)) 0 *ᵥ ψ)))) =
      ∑ q : Masks v,
        let G' := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G *
          terminal (physicalReadPathEnd 0 Cuts)
        ∑ y : FutureUseOutcomes m R A 0 Cuts,
          Tail (amplitudeDensity (G' *ᵥ nativeCCZOriginalLiteralClearRow π split tracks raw b q y ψ)) := by
  intro m C path raw E W R A terminal pad
  rw [← map_sum,← map_smul,nativeCCZOriginalLiteralLayer_density π split tracks b cap F hWidth G ψ s]
  simp only [map_sum]
  dsimp only [path,raw,W,terminal,R,A,C,m]

end QSampVerif.CCZInjection


