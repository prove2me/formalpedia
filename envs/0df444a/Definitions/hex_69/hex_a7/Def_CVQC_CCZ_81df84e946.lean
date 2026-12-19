-- Prove2me | Definitions.hex_69.hex_a7.Def_CVQC_CCZ_81df84e946
-- name    : CVQC_CCZ_81df84e946
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:57:30.04618+00:00
-- url     : https://prove2.me/theorems/69a72c1f-4729-55c9-a42e-6de0033c8418
-- title:
--   CCZ Native Original Ambient Layer
-- statement:
--   - **CCZ Native Original Ambient Layer.** Place the two independent residual key banks after the measured part of each exact original fourteen-use pad tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAmbientLayer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAmbientLayer.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAmbientLayer.lean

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

import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91



set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Original (v : ℕ) := Fin 14 → OriginalUsePads v
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Dead (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- Place the two independent residual key banks after the measured
part of each exact original fourteen-use pad tape. -/
noncomputable def nativeCCZOriginalLayerTapeEquiv {v : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) : Original v ≃ Masks v × (Live v × Dead v) :=
  (originalUseSuffixPadEquiv split tracks π b).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

/-- Average only the measured pads of the original fourteen-use layer.
The keyed output density retains both the surviving and retired pads
for the original syndrome and decoder continuation. -/
theorem nativeCCZOriginalLayer_densityAt {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (path : NativePacketReadPath ambient (nativeUseLayerGroupWidth v))
    (G : Matrix (Qubits ambient) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) (s : Live v × Dead v) :
    let m := nativeUseLayerGroupWidth v
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tracks π b
    let pad (p : Original v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    (Fintype.card (Masks v) : ℂ)⁻¹ • ∑ q : Masks v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 Cuts q
        (amplitudeDensity (G *ᵥ (pad (E.symm (q,s)) 0 *ᵥ ψ))) =
    nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
      U (fun k => (W k)ᴴ) terminal 0 Cuts G ψ := by
  intro m E W U pad terminal
  apply path.physicalSuffix_directOriginalPads W U terminal 0 Cuts (fun q => pad (E.symm (q,s)))
  · intro i _ hi
    exact (nativeUseLayerPrepareAt_unitary (Ref := Ref) v split tracks i hi).1
  · intro q
    have h (p : Original v) :
        loadedPadTransportAlong m (fun k => NativeUseLayerRegister v split tracks k Ref) W U (pad p)
          (nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π (E p).2.1 (E p).2.2)
          0 Cuts (E p).1 :=
      nativeUseLayer_originalPadTransport (Ref := Ref) v split tracks π b p
    simpa only [Equiv.apply_symm_apply] using h (E.symm (q,s))

/-- Expand a fixed original native reply path through all fourteen
injections on the actual padded input. The outer prover map is
rectangular, so its private quantum register may have arbitrary width. -/
theorem nativeCCZOriginalLayer_bornReplay {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (path : NativePacketReadPath ambient (nativeUseLayerGroupWidth v))
    (G : Matrix (Qubits ambient) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tracks π b
    let pad (p : Original v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    let terminal (s : Live v × Dead v) := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    (Fintype.card (Original v) : ℝ)⁻¹ * (∑ p : Original v, if path.passes 0 Cuts (E p).1 then
      bornWeight ((path.records 0 Cuts).foldl replayRecord (G *ᵥ (pad p 0 *ᵥ ψ))) else 0) =
    (Fintype.card (Live v × Dead v) : ℝ)⁻¹ * ∑ s : Live v × Dead v,
      (nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
        U (fun k => (W k)ᴴ) (terminal s) 0 Cuts G ψ).trace.re := by
  intro m E W U pad terminal
  apply path.bornReplay_directEquivOriginalPads W U 0 Cuts E pad terminal
  · intro i _ hi
    exact (nativeUseLayerPrepareAt_unitary (Ref := Ref) v split tracks i hi).1
  · intro p
    exact nativeUseLayer_originalPadTransport (Ref := Ref) v split tracks π b p

/-- Use the literal arbitrary prover's full raw history for the
fourteen-use pad average, including its original messages and every
raw reply wire. Only the native authenticated word is selected inside
each raw response. -/
theorem nativeCCZOriginalLayer_bornReplay_adaptive {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (P : Prover) (next : Transcript → Str)
    (start : ℕ) (past : Transcript) (a : Path P start Cuts) (hLen : start+Cuts ≤ P.steps.length)
    (raw : Fin 14 → UseRawRecord v)
    (G : Matrix (Qubits P.n) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tracks 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let fields := NativePacketPathFields.adaptive P next start Cuts a past
    let R := nativeUseLayerOriginalRawAt v split tracks π raw b
    let accept (k : ℕ) := nativeUseLayerOriginalAcceptAt v split tracks π raw b k (R k)
    ∀ (select : ∀ k, Qubits (fields.step k).outW.length → NativeMeasuredWord (m k)),
    let path := fields.readPath select accept
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tracks π b
    let pad (p : Original v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    let terminal (s : Live v × Dead v) := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    (Fintype.card (Original v) : ℝ)⁻¹ * (∑ p : Original v, if path.passes 0 Cuts (E p).1 then
      bornWeight (adaptivePath P next start Cuts a past (G *ᵥ (pad p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (Live v × Dead v) : ℝ)⁻¹ * ∑ s : Live v × Dead v,
      (nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
        U (fun k => (W k)ᴴ) (terminal s) 0 Cuts G ψ).trace.re := by
  intro m fields R accept select path E W U pad terminal
  have hRecords : path.records 0 Cuts = adaptiveRecords P next start Cuts a past :=
    NativePacketPathFields.adaptive_readPath_records P next start Cuts a past hLen select accept
  simpa only [adaptivePath_eq_replay,hRecords] using nativeCCZOriginalLayer_bornReplay π split tracks b path G ψ

end QSampVerif.CCZInjection


