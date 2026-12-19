-- Prove2me | Definitions.hex_bb.hex_84.Def_CVQC_CCZ_a9cecae2af
-- name    : CVQC_CCZ_a9cecae2af
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:16:25.740235+00:00
-- url     : https://prove2.me/theorems/bb84b83f-c55c-5c22-82c0-9a92846fa50b
-- title:
--   CCZ Native Original One Bad Adaptive High
-- statement:
--   - **CCZ Native Original One Bad Adaptive High.** The 140 original adaptive use replies admit the actual first relevant high injection charge for a designated arbitrary child. Later fixed syndrome and decoder masks use the same classification.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadAdaptiveHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadAdaptiveHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadAdaptiveHigh.lean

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

import Definitions.hex_49.hex_4d.Def_CVQC_CCZ_5854285036
import Definitions.hex_4e.hex_db.Def_CVQC_CCZ_d3c28599d7



set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

private abbrev Cuts := 14*10
private abbrev Regular (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad}
private abbrev Hist {n : ℕ} (v : ℕ) (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (nativeUseLayerGroupWidth v) step Cuts

private noncomputable def originalOneBadInjectionHighRead (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts)
    (s : SyndromeRegisters (Pad (Positions v))) (d : Fin 11 → Pad (Positions v) × Pad (Positions v)) :
    Option (NativePacketHighRead v) :=
  let table := nativeUseLayerTapeTable v q
  if h : ∃ j : Regular split bad, firstOneBadHighRead v split bad table s d = some (.inl j) then
    some ⟨oneBadReadBasis (.inl h.choose),oneBadReadSupport v split bad table s d (.inl h.choose),
      (firstOneBadHighRead_some v split bad table s d (.inl h.choose) h.choose_spec).1⟩
  else none

private theorem nativeUseOneBadInjectionAcceptedTrace_nonneg {v : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts)
    (magic : CoordinateTriple v → ℂ) (φ : CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ)
    (aux : Ref → ℂ) (G : Matrix Out (NativeUseLayerRegister v split tr Cuts Ref) ℂ) :
    0 ≤ nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic φ aux G := by
  unfold nativeUseOneBadInjectionAcceptedTrace
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun y _ => ?_
  apply mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun x _ => sq_nonneg _

set_option linter.style.haveILetI false in
/-- The 140 original adaptive use replies admit the actual first
relevant high injection charge for a designated arbitrary child.
Later fixed syndrome and decoder masks use the same classification. -/
theorem nativeCCZOriginalLayer_oneBad_adaptiveHigh_mass_le {v n : ℕ} {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (φ : Equiv.Perm (Positions v) → CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ)
    (hInput : ∀ π, nativePlainMass (nativeUseOneBadBareInput v bad (magic π) (φ π)) ≤ 1)
    (aux : Ref → ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (s : Hist v step → SyndromeRegisters (Pad (Positions v)))
    (d : Hist v step → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    letI : Fintype (Hist v step) := nativePacketPauliHistoryFintype m step Cuts
    let select := fun k (_ : Transcript) => @nativeCCZOriginalLayerSelector v cap k (step k).outW.length
    let K := nativePreparedPacketDirectHistoryOperator (C := fun k => NativeUseLayerRegister v split tr k Ref) m step
      select next initial (fun k _ => nativeUseLayerPrepareAt v split tr k) G
    let fields (h : Hist v step) : NativePacketPathFields n :=
      let p := nativePacketHistoryReadPath m step next initial h select (fun _ => ∅)
      ⟨p.step,p.msg,p.raw⟩
    let q (h : Hist v step) :=
      futureUseMasksEquiv m 0 Cuts (fun j => (nativePacketHistoryCut m step h (0+j.val)).2)
    let first h := firstOneBadHighRead v split bad (nativeUseLayerTapeTable v (q h)) (s h) (d h)
    let mass (h : Hist v step) (π : Equiv.Perm (Positions v)) :=
      if (∃ j : Regular split bad, first h = some (.inl j)) ∧
        ∀ k : Fin Cuts, m k ≤ ((List.ofFn ((fields h).raw k)).take cap).length then
        nativeUseOneBadInjectionAcceptedTrace v split tr π (nativeCCZOriginalLayerRaw v cap (fields h))
          bad (q h) (magic π) (φ π) aux (K Cuts h)
      else 0
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ h : Hist v step, mass h π) ≤
      (2 / 3 : ℝ) ^ (3^v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) G := by
  intro m select K fields q first mass
  letI : Fintype (Hist v step) := nativePacketPauliHistoryFintype m step Cuts
  let μ (h : Hist v step) := refMass (nativeUseLayerTerminalReference v split tr aux) (K Cuts h)
  let r (h : Hist v step) := originalOneBadInjectionHighRead v split bad (q h) (s h) (d h)
  have hPos (h : Hist v step) : 0 ≤ μ h :=
    (RCLike.nonneg_iff.mp ((nativeUseLayerTerminalReference_posSemidef v split tr aux).mul_mul_conjTranspose_same
      (K Cuts h)).trace_nonneg).1
  have hBound (h : Hist v step) (π : Equiv.Perm (Positions v)) : mass h π ≤ μ h := by
    unfold mass
    split
    next hOK =>
      obtain ⟨j,hj⟩ := hOK.1
      have h := nativeUseOneBadInjection_firstHigh_ref_le v split tr π (nativeCCZOriginalLayerRaw v cap (fields h))
        bad (q h) (magic π) (φ π) aux (K Cuts h) (s h) (d h) j hj (hInput π)
      exact h.trans (by split <;> first | exact le_rfl | exact hPos _)
    · exact hPos h
  have hTrap (h : Hist v step) (π : Equiv.Perm (Positions v)) (j : NativePacketHighRead v)
      (hj : r h = some j) (ht : ¬ j.support.map π.symm.toEmbedding ⊆ j.basis.unchecked) : mass h π = 0 := by
    simp only [r,originalOneBadInjectionHighRead] at hj
    split at hj
    next hFirst =>
      obtain rfl := Option.some.inj hj
      unfold mass
      split
      next hWide =>
        have hZero := nativeUseOneBadInjection_firstHigh_ref_le v split tr π
          (nativeCCZOriginalLayerRaw v cap (fields h)) bad (q h) (magic π) (φ π) aux (K Cuts h)
          (s h) (d h) hFirst.choose hFirst.choose_spec (hInput π)
        rw [if_neg ht] at hZero
        exact le_antisymm hZero (nativeUseOneBadInjectionAcceptedTrace_nonneg split tr π
          (nativeCCZOriginalLayerRaw v cap (fields h)) bad (q h) (magic π) (φ π) aux (K Cuts h))
      · rfl
    · cases hj
  have hMass (h : Hist v step) (π : Equiv.Perm (Positions v)) :
      (if (r h).isSome then mass h π else 0) = mass h π := by
    by_cases hFirst : ∃ j : Regular split bad, first h = some (.inl j)
    · have hTrue : ∃ j : Regular split bad,
          firstOneBadHighRead v split bad (nativeUseLayerTapeTable v (q h)) (s h) (d h) = some (.inl j) := hFirst
      simp only [r,originalOneBadInjectionHighRead,dif_pos hTrue,Option.isSome_some,if_true]
    · have hNo : ¬ ((∃ j : Regular split bad, first h = some (.inl j)) ∧
          (∀ k : Fin Cuts, m k ≤ ((List.ofFn ((fields h).raw k)).take cap).length)) :=
        fun hh => hFirst hh.1
      simp only [mass,if_neg hNo,ite_self]
  have h := nativePacketFirstHigh_mass_le r mass μ hPos hBound hTrap
  simp only [hMass] at h
  rw [show ∑ h : Hist v step, μ h = refMass (nativeUseLayerLiveReference v split tr 0 aux) G from
    nativeCCZOriginalLayer_adaptiveReference split tr aux cap step next initial G] at h
  exact h

end QSampVerif.CCZInjection


