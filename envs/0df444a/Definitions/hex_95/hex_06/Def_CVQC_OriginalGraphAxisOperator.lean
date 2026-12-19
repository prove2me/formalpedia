-- Prove2me | Definitions.hex_95.hex_06.Def_CVQC_OriginalGraphAxisOperator
-- name    : CVQC_OriginalGraphAxisOperator
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:54:07.408236+00:00
-- url     : https://prove2.me/theorems/9506aa70-993c-5080-9a7b-cdf13c606b5a
-- title:
--   Recorded graph-source axis operator and active replies
-- statement:
--   The recorded source axis retickets the baseline preparation path, resamples the specified fresh labels, and expresses its raw orientation operator in the majority basis. The active slot set identifies the marked addresses and each active reply comes from the original recorded path at that slot. These shared definitions come from the authenticated producer and packed source consumer.
--
--   [ProtocolNativePristineCanonicalRecordedCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell.lean), [ProtocolOriginalRankedGraphCommonSourcePath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCommonSourcePath.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell.lean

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

import Definitions.hex_22.hex_ec.Def_CVQC_GraphState_b512cd76ee
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Matrix Classical

noncomputable def originalGraphRecordedAxisOperator {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup)
    [NeZero p.side] {m : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (modes : List RSPComputationMode) (hFull : windows.before.length = p.side * p.side)
    (site : Fin m ↪ ℕ) (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
    (base : NativeSourceLowFixedPath P S p.security p.depth windows family)
    (marks : Finset (Fin (p.side * p.side))) (copied : Fin (p.side * p.side) → Bool)
    (tickets : Fin m → (Qubits 2 × Bool) × Qubits 4)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (side : Bool) :
    let I (i : Fin (p.side * p.side)) :=
      NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let raw := (∀ i : Fin (p.side * p.side), Qubits 9 ⊕ (I i × Qubits 9)) ×
      ({j : Fin (nativeSourceWidth P.n (p.side * p.side)) //
        j ∉ Set.range (nativeSourceLiveCore P.n (p.side * p.side))} → Bool)
    raw → Matrix (Qubits P.n) ((RSPTagVertex p.side → Bool) × (Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool))) ℂ :=
  let reticketed (j : ℕ) := {coins j with
    equatorial := Function.extend site (fun i => (tickets i).1.1) (fun i => (coins i).equatorial) j}
  let request := rspIndexedRequest p.calibration p.defect modes reticketed
  let path := base.withFreshLabels request fresh
  fun z => (nativeSourceOrientationPathOperator (fun i => (path.retained (Fin.cast hFull.symm i) side).ideal)
    marks (fun i => NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val))
    (fun i => (path.retained (Fin.cast hFull.symm i) side).marked) copied
    (cast (congrArg (fun j => Matrix (Qubits (nativeSourceWidth P.n j)) (Qubits (nativeSourceWidth P.n j)) ℂ) hFull)
      path.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n p.side)

noncomputable def originalGraphRecordedActiveSlots {r m : ℕ} [NeZero r] (hSize : m ≤ r*r)
    (marks : Finset (RSPTagVertex r)) : Finset (Fin m) :=
  Finset.univ.filter fun i => nativeSourceGraphPrefixAddresses hSize (.inl i) ∈ marks

noncomputable def originalGraphRecordedActiveReply {S : QFHEScheme} {P : Prover} {κ L r m : ℕ}
    [NeZero r] {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (hSize : m ≤ r*r) (hSlot : m ≤ windows.before.length) (marks : Finset (RSPTagVertex r))
    (base : NativeSourceLowFixedPath P S κ L windows family) (j : ↥(originalGraphRecordedActiveSlots hSize marks)) : Bool :=
  nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot)) (base.raw (j.val.castLE hSlot)).2 0

end QSampVerif.HNTest.NativeMeasurement


