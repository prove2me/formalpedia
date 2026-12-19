-- Prove2me | Definitions.hex_f0.hex_b5.Def_CVQC_CCZ_1b1aab4f1f
-- name    : CVQC_CCZ_1b1aab4f1f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:20:07.487873+00:00
-- url     : https://prove2.me/theorems/f0b58ca2-6810-59c7-a150-1da47029d62d
-- title:
--   CCZ Native Original Node Accepted Average
-- statement:
--   - **CCZ Native Original Node Accepted Average.** Original strict key decoding reads the scheduled lengths and raw words independently of the verifier commands carried by the fields.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage.lean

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

import Definitions.hex_0b.hex_65.Def_CVQC_CCZ_aa74dbe3bb
import Definitions.hex_fc.hex_61.Def_CVQC_CCZ_a89401f9ea



set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev OriginalKeys (v : ℕ) := (Fin 14 → OriginalUsePads v) × (CheckKeys v × DecoderPairKeys v)
private abbrev Use (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)

attribute [local irreducible] originalNodeRetainedTapeEquiv nativeCCZOriginalLayerTapeEquiv

/-- Original strict key decoding reads the scheduled lengths and raw
words independently of the verifier commands carried by the fields. -/
theorem originalNodeTapeGuards_changeMessage {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (msg : ℕ → Str) (k : OriginalKeys v) (b : Labels) :
    originalNodeTapeGuards π split tr cap {F with msg := msg} k.1 k.2.1 k.2.2 b =
      originalNodeTapeGuards π split tr cap F k.1 k.2.1 k.2.2 b := by
  cases F
  rfl

/-- Inverting the original node pad tape, its three chronological
read masks determine all strict guards. The outgoing retained pad and
both retired key fibers are independent of those guard decisions. -/
theorem originalNodeTapeGuards_retainedTape {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (b : Labels) (u : Use v) (s : SynWord v × SynWord v)
    (d : OriginalDecoderPauliTape v) (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3) :
    let p := (originalNodeRetainedTapeEquiv π split tr b.1 b.2).symm (u,s,d,r,i,l)
    originalNodeTapeGuards π split tr cap F p.1 p.2.1 p.2.2 b ↔
      (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1).passes 0 Cuts u ∧
      (36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length ∧
        zeroSyndromeAccepted v π ((nativeOriginalSyndromeMaskEquiv v).symm s)
          (nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap (F.raw 141)))) ∧
      (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π b.2).passes 0 11 d := by
  intro p
  let E := originalNodeRetainedTapeEquiv π split tr b.1 b.2
  let M := nativeCCZOriginalLayerTapeEquiv π split tr b.1
  let K := nodeSyndromeInputKeyEquiv v ((M p.1).2.1,p.2.1)
  have he : E p = (u,s,d,r,i,l) := E.apply_symm_apply _
  have hRead := originalNodeRetainedTape_readMasks π split tr b.1 b.2 p
  have hp := originalNodePauliTapeEquiv_apply π split tr b.1 p.1 p.2.1 p.2.2
  dsimp only at hRead hp
  have hSyn : (nativeOriginalSyndromeMaskEquiv v) (syndromeReportKeys (runSyndromeKeys K)) = s := by
    have hs : (E p).2.1 = s := by rw [he]
    refine Eq.trans ?_ (hRead.2.1.symm.trans hs)
    unfold K
    rw [nodeSyndromeInputKeyEquiv_apply,hp]
  have hSyn' : syndromeReportKeys (runSyndromeKeys K) = (nativeOriginalSyndromeMaskEquiv v).symm s :=
    (nativeOriginalSyndromeMaskEquiv v).eq_symm_apply.mpr hSyn
  change ((nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1).passes 0 Cuts (E p).1 ∧
    originalNodeSyndromePasses π cap F K ∧
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π b.2).passes 0 11 (E p).2.2.1) ↔ _
  rw [he]
  unfold originalNodeSyndromePasses
  rw [hSyn']

/-- One clear refinement of the original guarded node on the physical
ciphertext workspace. All complete native replies remain unchanged. -/
noncomputable def originalNodeRefinedPhysicalDensity {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (keys : OriginalKeys v) (b : Labels) (ψ : QState n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let m := nativeUseLayerGroupWidth v
  let u := nativeCCZOriginalLayerTapeEquiv π split tr b.1 keys.1
  let t := originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys
  let s := nodeSyndromeInputKeyEquiv v (u.2.1,keys.2.1)
  let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1
  let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
  originalNodePhysicalAfterUse π cap F s b.2 t.2.2.1
    (nativePacketPhysicalSuffix m use.step use.msg use.raw use.select use.accept 0 Cuts t.1
      (amplitudeDensity (K *ᵥ ψ)))

/-- A missing strict guard makes its original refined dyad zero,
including when the actual prover reply schedule ends inside the node. -/
theorem originalNodeRefinedPhysicalDensity_zero_of_guard {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (keys : OriginalKeys v) (b : Labels) (ψ : QState n)
    (h : ¬ originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b) :
    originalNodeRefinedPhysicalDensity π split tr cap F keys b ψ = 0 := by
  let u := nativeCCZOriginalLayerTapeEquiv π split tr b.1 keys.1
  let t := originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys
  let s := nodeSyndromeInputKeyEquiv v (u.2.1,keys.2.1)
  have hReplay := originalNodeCompletePhysical_eq_replay π split tr b.1 cap F t.1 s b.2 t.2.2.1 ψ
  dsimp only at hReplay
  let check :=
    (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1).passes 0 Cuts t.1 ∧
    originalNodeSyndromePasses π cap F s ∧
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π b.2).passes 0 11 t.2.2.1
  have hc : ¬ check := h
  rwa [if_neg hc] at hReplay

/-- A short clipped response in the 140 original use rounds gives
zero accepted density regardless of the chosen refinement and keys. -/
theorem originalNodeRefinedPhysicalDensity_zero_of_short {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (keys : OriginalKeys v) (b : Labels) (ψ : QState n)
    (h : ¬ ∀ k : Fin Cuts,
      nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length) :
    originalNodeRefinedPhysicalDensity π split tr cap F keys b ψ = 0 := by
  let u := nativeCCZOriginalLayerTapeEquiv π split tr b.1 keys.1
  let t := originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys
  let I := originalNodeFieldSuffix F 1
  let R := nativeCCZOriginalLayerReadPath cap I π split tr b.1
  have ht := originalNodeRetainedTape_readMasks π split tr b.1 b.2 keys
  have hm := originalNodePauliTapeEquiv_apply π split tr b.1 keys.1 keys.2.1 keys.2.2
  dsimp only at ht hm
  have hKey : t.1 = u.1 := ht.1.trans (congrArg Prod.fst hm)
  have hR : ¬ R.passes 0 Cuts t.1 := by
    rw [hKey]
    intro good
    exact h ((nativeCCZOriginalLayerReadPath_passes_decoders cap I π split tr b.1 keys.1).1 good).1
  let X := answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ ψ
  change (originalNodePhysicalAfterUse π cap F (nodeSyndromeInputKeyEquiv v (u.2.1,keys.2.1)) b.2 t.2.2.1)
    (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) R.step R.msg R.raw R.select R.accept 0 Cuts
      t.1 (amplitudeDensity X)) = 0
  unfold amplitudeDensity
  rw [R.physicalSuffix_eq_replay,if_neg hR,map_zero]

/-- The exact original guarded Kraus row for one decoded refinement
and the same complete adaptive raw replies. -/
theorem originalNodeRefinedPhysicalDensity_eq_ite {v : ℕ}
    (P : Prover) (next : Transcript → Str) (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (keys : OriginalKeys v) (b : Labels) (ψ : QState P.n) :
    let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start h a initial) k
    let records := ((adaptiveRecords P next start h a initial).drop k).take Rounds
    originalNodeRefinedPhysicalDensity π split tr cap F keys b ψ =
      if originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b then
        amplitudeDensity (records.foldl replayRecord ψ)
      else 0 := by
  intro F records
  let guard := originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b
  let u := nativeCCZOriginalLayerTapeEquiv π split tr b.1 keys.1
  let t := originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys
  let s := nodeSyndromeInputKeyEquiv v (u.2.1,keys.2.1)
  have hReplay := originalNodeNativeAdaptive_density P next start h k a initial hAll hWin π split tr b.1 cap
    t.1 s b.2 t.2.2.1 ψ
  dsimp only at hReplay
  let check :=
    (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1).passes 0 Cuts t.1 ∧
    originalNodeSyndromePasses π cap F s ∧
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π b.2).passes 0 11 t.2.2.1
  by_cases hc : check
  · rw [if_pos (show guard from hc)]
    rwa [if_pos hc] at hReplay
  · rw [if_neg (show ¬guard from hc)]
    rwa [if_neg hc] at hReplay

/-- One node's accepted physical density is the sum over its strict
clear refinements on the identical adaptive transcript window. -/
theorem originalNodeRefinedPhysicalDensity_sum {v : ℕ}
    (P : Prover) (next : Transcript → Str) (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (keys : OriginalKeys v) (ψ : QState P.n) :
    let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start h a initial) k
    let records := ((adaptiveRecords P next start h a initial).drop k).take Rounds
    (∑ b : Labels, originalNodeRefinedPhysicalDensity π split tr cap F keys b ψ) =
      if ∃ b : Labels, originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b then
        amplitudeDensity (records.foldl replayRecord ψ)
      else 0 := by
  intro F records
  let X := amplitudeDensity (records.foldl replayRecord ψ)
  let guard (b : Labels) := originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b
  have hRef (b : Labels) : originalNodeRefinedPhysicalDensity π split tr cap F keys b ψ = if guard b then X else 0 :=
    originalNodeRefinedPhysicalDensity_eq_ite P next start h k a initial hAll hWin π split tr cap keys b ψ
  calc
    _ = ∑ b : Labels, if guard b then X else 0 := Finset.sum_congr rfl (fun b _ => hRef b)
    _ = _ := originalNodeTapeGuards_sum π split tr cap F keys.1 keys.2.1 keys.2.2 X

attribute [local irreducible] originalNodeRefinedPhysicalDensity

/-- Average the physical node on the original unconditional key tape.
Each label uses the same complete adaptive window. The six independent
fibers are its three consumed measurement tapes, both retired pad
banks and the original live three-packet pad. -/
theorem originalNodeRefinedPhysicalDensity_average {v : ℕ}
    (P : Prover) (next : Transcript → Str) (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (ψ : OriginalKeys v → QState P.n) :
    let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start h a initial) k
    let records := ((adaptiveRecords P next start h a initial).drop k).take Rounds
    let U := Use v
    let S := SynWord v × SynWord v
    let B := OriginalDecoderPauliTape v
    let R := Lower v
    let I := Inactive v
    let L := RegisterKeys v 3
    (Fintype.card (OriginalKeys v) : ℂ)⁻¹ • ∑ keys : OriginalKeys v,
      (if ∃ b : Labels, originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b then
        amplitudeDensity (records.foldl replayRecord (ψ keys)) else 0) =
      ∑ b : Labels,
        let E := originalNodeRetainedTapeEquiv π split tr b.1 b.2
        ((Fintype.card U : ℂ) * (Fintype.card S : ℂ) * (Fintype.card B : ℂ) * (Fintype.card R : ℂ) *
          (Fintype.card I : ℂ) * (Fintype.card L : ℂ))⁻¹ •
          ∑ u : U, ∑ s : S, ∑ d : B, ∑ r : R, ∑ i : I, ∑ l : L,
            let keys := E.symm (u,s,d,r,i,l)
            originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys) := by
  intro F records U S B R I L
  let w : ℂ := (Fintype.card (OriginalKeys v) : ℂ)⁻¹
  let D (keys : OriginalKeys v) (b : Labels) := originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys)
  have hNode (keys : OriginalKeys v) := originalNodeRefinedPhysicalDensity_sum P next start h k a initial
    hAll hWin π split tr cap keys (ψ keys)
  calc
    _ = w • ∑ keys : OriginalKeys v, ∑ b : Labels, D keys b :=
      congrArg (w • ·) (Finset.sum_congr rfl fun keys _ => (hNode keys).symm)
    _ = ∑ b : Labels, w • ∑ keys : OriginalKeys v, D keys b := by
      rw [Finset.sum_comm,Finset.smul_sum]
    _ = _ := Finset.sum_congr rfl fun b _ => originalNodeRetainedTape_average π split tr b.1 b.2 (fun keys => D keys b)

/-- Group the original node's admitted readout by its surviving key.
The remainder may depend on the decoded label and the surviving pad
while its linear action keeps every physical output matrix intact. -/
theorem originalNodeRefinedPhysicalReadout_average {v : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (P : Prover) (next : Transcript → Str) (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (ψ : OriginalKeys v → QState P.n)
    (read : Labels → RegisterKeys v 3 → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start h a initial) k
    let records := ((adaptiveRecords P next start h a initial).drop k).take Rounds
    let U := Use v
    let S := SynWord v × SynWord v
    let B := OriginalDecoderPauliTape v
    let R := Lower v
    let I := Inactive v
    let L := RegisterKeys v 3
    (Fintype.card (OriginalKeys v) : ℂ)⁻¹ • ∑ keys : OriginalKeys v, ∑ b : Labels,
      (if originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b then
        read b (originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys).2.2.2.2.2
          (amplitudeDensity (records.foldl replayRecord (ψ keys))) else 0) =
      ∑ b : Labels,
        let E := originalNodeRetainedTapeEquiv π split tr b.1 b.2
        ((Fintype.card U : ℂ) * (Fintype.card S : ℂ) * (Fintype.card B : ℂ) * (Fintype.card R : ℂ) *
          (Fintype.card I : ℂ) * (Fintype.card L : ℂ))⁻¹ •
          ∑ u : U, ∑ s : S, ∑ d : B, ∑ r : R, ∑ i : I, ∑ l : L,
            let keys := E.symm (u,s,d,r,i,l)
            read b l (originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys)) := by
  intro F records U S B R I L
  let E (b : Labels) := originalNodeRetainedTapeEquiv π split tr b.1 b.2
  let w : ℂ := (Fintype.card (OriginalKeys v) : ℂ)⁻¹
  let D (keys : OriginalKeys v) (b : Labels) :=
    read b (E b keys).2.2.2.2.2 (originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys))
  have hRow (keys : OriginalKeys v) (b : Labels) : D keys b =
      if originalNodeTapeGuards π split tr cap F keys.1 keys.2.1 keys.2.2 b then
        read b (E b keys).2.2.2.2.2
          (amplitudeDensity (records.foldl replayRecord (ψ keys))) else 0 := by
    unfold D
    rw [originalNodeRefinedPhysicalDensity_eq_ite P next start h k a initial hAll hWin π split tr cap keys b]
    split
    · rfl
    · exact map_zero _
  calc
    _ = w • ∑ keys : OriginalKeys v, ∑ b : Labels, D keys b :=
      congrArg (w • ·) (Finset.sum_congr rfl fun keys _ => Finset.sum_congr rfl fun b _ => (hRow keys b).symm)
    _ = ∑ b : Labels, w • ∑ keys : OriginalKeys v, D keys b := by rw [Finset.sum_comm,Finset.smul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [originalNodeRetainedTape_average π split tr b.1 b.2 (fun keys => D keys b)]
      simp only [D,E,Equiv.apply_symm_apply]
      rfl

/-- The original retained-key average can be taken after the actual
guarded density is formed. This permits short and absent native replies
and permits conditioning on the physically selected members. -/
theorem originalNodeRefinedPhysicalReadout_retainedAverage {v n : ℕ} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (ψ : OriginalKeys v → QState n)
    (selected : Labels → Prop) [DecidablePred selected]
    (read : Labels → RegisterKeys v 3 → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let U := Use v
    let S := SynWord v × SynWord v
    let B := OriginalDecoderPauliTape v
    let R := Lower v
    let I := Inactive v
    let L := RegisterKeys v 3
    (Fintype.card (OriginalKeys v) : ℂ)⁻¹ • ∑ keys : OriginalKeys v, ∑ b : Labels,
      (if selected b then read b (originalNodeRetainedTapeEquiv π split tr b.1 b.2 keys).2.2.2.2.2
        (originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys)) else 0) =
      ∑ b : Labels,
        let E := originalNodeRetainedTapeEquiv π split tr b.1 b.2
        ((Fintype.card U : ℂ) * (Fintype.card S : ℂ) * (Fintype.card B : ℂ) * (Fintype.card R : ℂ) *
          (Fintype.card I : ℂ) * (Fintype.card L : ℂ))⁻¹ •
          ∑ u : U, ∑ s : S, ∑ d : B, ∑ r : R, ∑ i : I, ∑ l : L,
            let keys := E.symm (u,s,d,r,i,l)
            if selected b then read b l (originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys)) else 0 := by
  intro U S B R I L
  let E (b : Labels) := originalNodeRetainedTapeEquiv π split tr b.1 b.2
  let D (keys : OriginalKeys v) (b : Labels) :=
    if selected b then read b (E b keys).2.2.2.2.2
      (originalNodeRefinedPhysicalDensity π split tr cap F keys b (ψ keys)) else 0
  change _ • (∑ keys : OriginalKeys v, ∑ b : Labels, D keys b) = _
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [originalNodeRetainedTape_average π split tr b.1 b.2 (fun keys => D keys b)]
  simp only [D,E,Equiv.apply_symm_apply]
  rfl

/-- Reverse the actual six-fiber split in the guarded physical node.
Once the syndrome, decoder and retained keys are fixed, the complete
physical thirteen-round continuation is independent of the use mask. -/
theorem originalNodeRefinedPhysicalDensity_recovered {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (b : Labels)
    (u : Use v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (r : Lower v) (i : Inactive v) (k : RegisterKeys v 3) (ψ : OriginalKeys v → QState n) :
    let E := originalNodeRetainedTapeEquiv π split tr b.1 b.2
    let last := (originalDecoderFinalActivePadTape π b.2).symm (i,k)
    let pair := (originalDecoderInputPadTape v).symm (d,last)
    let syn := (nativeOriginalSyndromePadTape v).symm (s,pair.1)
    let prior := (nodeSyndromeInputKeyEquiv v).symm syn
    let old := (nativeCCZOriginalLayerTapeEquiv π split tr b.1).symm (u,prior.1,r)
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b.1
    let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    originalNodeRefinedPhysicalDensity π split tr cap F (E.symm (u,s,d,r,i,k)) b (ψ (E.symm (u,s,d,r,i,k))) =
      originalNodePhysicalAfterUse π cap F syn b.2 d
        (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 Cuts u
          (amplitudeDensity (K *ᵥ ψ (old,prior.2,pair.2)))) := by
  intro E last pair syn prior old use K
  let p := E.symm (u,s,d,r,i,k)
  let M := nativeCCZOriginalLayerTapeEquiv π split tr b.1
  have hE : E p = (u,s,d,r,i,k) := E.apply_symm_apply _
  have hRecovered := originalNodeRetainedTapeEquiv_symm π split tr b.1 b.2 u s d r i k
  dsimp only at hRecovered
  have hp : p = (old,prior.2,pair.2) := by
    dsimp only [p,E,old,prior,syn,pair,last]
    exact hRecovered
  have hM : M old = (u,prior.1,r) := M.apply_symm_apply _
  have hSyn : nodeSyndromeInputKeyEquiv v ((M p.1).2.1,p.2.1) = syn := by
    rw [hp]
    change nodeSyndromeInputKeyEquiv v ((M old).2.1,prior.2) = syn
    rw [hM]
    change nodeSyndromeInputKeyEquiv v prior = syn
    exact (nodeSyndromeInputKeyEquiv v).apply_symm_apply syn
  unfold originalNodeRefinedPhysicalDensity
  change originalNodePhysicalAfterUse π cap F (nodeSyndromeInputKeyEquiv v ((M p.1).2.1,p.2.1)) b.2 (E p).2.2.1
    (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 Cuts (E p).1
      (amplitudeDensity (K *ᵥ ψ p))) = _
  rw [hSyn,hE,hp]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


