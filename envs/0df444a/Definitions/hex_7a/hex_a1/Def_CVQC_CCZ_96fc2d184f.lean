-- Prove2me | Definitions.hex_7a.hex_a1.Def_CVQC_CCZ_96fc2d184f
-- name    : CVQC_CCZ_96fc2d184f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:34:32.084117+00:00
-- url     : https://prove2.me/theorems/7aa180be-f0bb-55b6-bd84-af08312cf02d
-- title:
--   CCZ Native Original Adaptive Node Future High
-- statement:
--   - **CCZ Native Original Adaptive Node Future High.** The first-high event across all 154 actual original replies spends one authentication factor of the current full physical frontier's reference, after the exact average over still-live outside pads.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeFutureHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeFutureHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeFutureHigh.lean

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

import Definitions.hex_a6.hex_81.Def_CVQC_CCZ_5c9701cde7
import Definitions.hex_b7.hex_a1.Def_CVQC_CCZ_5d649bde68
import Definitions.hex_31.hex_c1.Def_CVQC_CCZ_302ea4bfa5



set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Cuts := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v

/-- The first-high event across all 154 actual original replies spends
one authentication factor of the current full physical frontier's
reference, after the exact average over still-live outside pads. -/
theorem originalNodeAdaptiveFutureHighMass_total_le {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (bad : Fin 14) (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1) :
    let m := nativeUseLayerGroupWidth v
    let s := step 0
    let use (j : ℕ) := step (1+j)
    letI := nativePacketPauliHistoryFintype m use Cuts
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (use j).outW.length => nativeCCZOriginalLayerSelector v cap j raw
    let C (j : ℕ) := NativeUseLayerRegister v split tr j (P.Load node member)
    letI : ∀ j, Fintype (C j) := fun j =>
      inferInstanceAs (Fintype (NativeUseLayerRegister v split tr j (P.Load node member)))
    let fields (r : Qubits s.outW.length) : NativePacketPathFields n := ⟨fun _ => s,fun _ => next initial,fun _ => r⟩
    let G₀ (r : Qubits s.outW.length) := P.originalNodeEncoderOuter node member split tr (fields r) G
    let start (r : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn r)]
    let K (r : Qubits s.outW.length) := nativePreparedPacketDirectHistoryOperator (C := C) m use select next (start r)
      (fun j _ => nativeUseLayerPrepareAt v split tr j) (G₀ r)
    let useFields (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use Cuts) : NativePacketPathFields n :=
      let path := nativePacketHistoryReadPath m use next (start r) h select (fun _ => ∅)
      ⟨path.step,path.msg,path.raw⟩
    let q (h : NativePacketPauliHistory m use Cuts) :=
      futureUseMasksEquiv m 0 Cuts (fun j => (nativePacketHistoryCut m use h (0+j.val)).2)
    let tail (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use Cuts) :=
      nativePacketPauliTranscript m use next (start r) Cuts h
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceChart p future all
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix D D
    let B := P.fullNodeBankBasis node member
    let ρ := (liveReference (NativeNodeFullBank → Report v) Ω).submatrix B B
    (∑ r : Qubits s.outW.length, ∑ h : NativePacketPauliHistory m use Cuts,
      P.originalNodeAdaptiveFutureHighMass node member split tr cap step next (tail r h)
        (useFields r h) bad (q h) magic opened order future all hApart hAll ψ ξ (K r Cuts h)) ≤
      (2/3 : ℝ)^(3^v) * refMass ρ G := by
  intro m s use select C fields G₀ start K useFields q tail p D Ω B ρ
  letI := nativePacketPauliHistoryFintype m use Cuts
  let L := P.originalNodeParentReferenceEquiv node member split tr
  let records (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use Cuts) (i : Fin 14) :=
    (useBankRawRecordEquiv v).symm (nativeCCZOriginalLayerRaw v cap (useFields r h) i)
  let Ω₁ (raw : Fin 14 → UseBankReports v) :=
    ((Matrix.of (fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0) ⊗ₖ liveReference (Alt v) Ω).submatrix L L)
  let charge (r : Qubits s.outW.length) (h : NativePacketPauliHistory m use Cuts) :=
    P.originalNodeAdaptiveTailBudget node member cap step next (tail r h)
      (P.originalNodeUseTerminalOuter node member split tr (records r h) (K r Cuts h))
      (liveReference (RegisterBasis v 3) (Ω₁ (records r h)))
  let δ := (2/3 : ℝ)^(3^v)
  have hCharge : (∑ r : Qubits s.outW.length, ∑ h : NativePacketPauliHistory m use Cuts, charge r h) = refMass ρ G := by
    have h := P.originalNodeAdaptiveReference_total node member split tr (liveReference (Alt v) Ω) cap step next initial G
    dsimp only at h
    have hInput := P.originalNodeAdaptiveReference_fullBankInput node member split tr Ω G
    dsimp only at hInput
    exact h.trans hInput
  calc
    _ ≤ ∑ r : Qubits s.outW.length, ∑ h : NativePacketPauliHistory m use Cuts, δ * charge r h := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro h _
      exact P.originalNodeAdaptiveFutureHighMass_le node member split tr cap step next (tail r h)
        (useFields r h) bad (q h) aux magic opened order future all hApart hAll ψ hNorm ξ (K r Cuts h) hMagic
    _ = _ := by simp only [← Finset.mul_sum,hCharge,δ]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


