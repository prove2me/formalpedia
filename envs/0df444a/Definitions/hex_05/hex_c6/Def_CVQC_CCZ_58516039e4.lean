-- Prove2me | Definitions.hex_05.hex_c6.Def_CVQC_CCZ_58516039e4
-- name    : CVQC_CCZ_58516039e4
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:43:54.430647+00:00
-- url     : https://prove2.me/theorems/05c698a6-5230-5d63-ab01-634e979b118f
-- title:
--   CCZ Native Original Literal Charge
-- statement:
--   - **CCZ Native Original Literal Charge.** The next frontier reference charge indexed by a complete literal node path and its three original Pauli tapes.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLiteralCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralCharge.lean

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

import Definitions.hex_ab.hex_cc.Def_CVQC_CCZ_4411e42e4e



set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Use := 14*10
private abbrev Label (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BW (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := SyndromeRetiredBank v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

private theorem sumAdaptiveHistory {A B C D E F : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (f : (A × B) × (C × D × E × F) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f ((a,b),c,d,e,r) := by
  simp only [Fintype.sum_prod_type]

private theorem sumRawHistory {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A × B × C × D → ℝ) :
    (∑ x, f x) = ∑ a, ∑ b, ∑ c, ∑ d, f (a,b,c,d) := by
  simp only [Fintype.sum_prod_type]

/-- The next frontier reference charge indexed by a complete literal
node path and its three original Pauli tapes. -/
noncomputable def originalNodeLiteralPlacedCharge {n roles later : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (all : Placed v roles ambient) (advance : Placed v later ambient) (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (i : Inactive v) (l : Lower v) : ℝ :=
  let records (j : Fin 14) := (useBankRawRecordEquiv v).symm
    (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) j)
  let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (L.originalNodeEncoderOuter node member split tr F G)
  L.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records
    (originalPlacedTailReports v cap F) Q i l

attribute [local irreducible] originalNodeLiteralPlacedCharge originalNodePlacedFrontierBellCharge

/-- Summing the exact charges of the original 154-round native raw word
and its Pauli tapes conserves the incoming physical reference mass. -/
theorem originalNodeLiteralPlacedCharge_total {roles outside later : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (prior : Transcript)
    (hLength : start+154 ≤ P.steps.length)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (L.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (L.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (L.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, L.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) :
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix
      (ambientPacketBasis all) (ambientPacketBasis all)
    (∑ raw : Path P start Rounds, ∑ q : Label v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : Inactive v, ∑ l : Lower v,
        L.originalNodeLiteralPlacedCharge node member split tr cap
          (NativePacketPathFields.adaptive P next start Rounds raw prior) q s d all advance ξ G i l) = refMass Ω G := by
  intro Ω
  let step (j : ℕ) := nativePacketProverStep P (start+j)
  let U := NativePacketPauliHistory (nativeUseLayerGroupWidth v) (fun k => nativePacketProverStep P (start+1+k)) Use
  let B := NativePacketPauliHistory (fun _ => BW v) (fun k => nativePacketProverStep P (start+143+k)) 11
  letI : Fintype U := nativePacketPauliHistoryFintype (nativeUseLayerGroupWidth v) _ Use
  letI : Fintype B := nativePacketPauliHistoryFintype (fun _ => BW v) _ 11
  let E := originalCCZNodeAdaptiveHistoryEquiv v P start
  let src (x : Path P start Rounds × Label v × (Syn v × Syn v) × OriginalDecoderPauliTape v) :=
    let F := NativePacketPathFields.adaptive P next start Rounds x.1 prior
    ∑ i : Inactive v, ∑ l : Lower v,
      L.originalNodeLiteralPlacedCharge node member split tr cap F x.2.1 x.2.2.1 x.2.2.2 all advance ξ G i l
  let dest (x : OriginalCCZNodeAdaptiveHistory v P start) :=
    let result := L.originalNodeAdaptiveUseResult node member split tr cap step next prior G x.1.1 x.1.2
    let F := originalNodeAdaptiveTailFields v cap step next result.1 x.2.1 x.2.2.2.1 x.2.2.2.2
    let d := originalDecoderAdaptivePauliTape v (fun j => step (143+j)) x.2.2.2.2
    let Q := L.originalNodeCiphertextTail node member cap F x.2.2.1 d
      (L.originalNodeUseTerminalOuter node member split tr result.2.1 result.2.2)
    ∑ i : Inactive v, ∑ l : Lower v,
      L.originalNodePlacedFrontierBellCharge node member split tr all advance ξ result.2.1
        (originalPlacedTailReports v cap F) Q i l
  letI : Fintype (OriginalCCZNodeAdaptiveHistory v P start) :=
    inferInstanceAs (Fintype ((Qubits (step 0).outW.length × U) ×
      (Qubits (step 141).outW.length × (Syn v × Syn v) × Qubits (step 142).outW.length × B)))
  have hPoint (x : Path P start Rounds × Label v × (Syn v × Syn v) × OriginalDecoderPauliTape v) :
      src x = dest (E x) := by
    obtain ⟨raw,q,s,d⟩ := x
    let f := originalCCZNodeRawSplit P start
    generalize hSplit : f raw = blocks
    obtain ⟨⟨⟨⟨first,uses⟩,syn⟩,inv⟩,bell⟩ := blocks
    have hr : raw = f.symm ((((first,uses),syn),inv),bell) := by
      exact (f.symm_apply_apply raw).symm.trans (congrArg f.symm hSplit)
    -- The public charge is the same term under the exact original path reindexing.
    rw [hr]
    have he := originalCCZNodeAdaptiveHistoryEquiv_apply_split v P start first uses syn inv bell q s d
    change E (f.symm ((((first,uses),syn),inv),bell),q,s,d) = _ at he
    rw [he]
    unfold src dest
    dsimp only
    rw [originalCCZNodeRawSplit_symm_apply]
    obtain ⟨hUse,hReports,hCipher⟩ := L.originalNodeChargeHistory_eq node member split tr P next start cap prior
      first uses syn inv bell q s d hLength G
    let F := NativePacketPathFields.adaptive P next start (1+(Use+13))
      (appendPath P start 1 (Use+13) first (appendPath P (start+1) Use 13 uses
        (appendPath P (start+141) 1 12 syn (appendPath P (start+142) 1 11 inv bell)))) prior
    let reports (j : Fin 14) := (useBankRawRecordEquiv v).symm
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) j)
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    unfold originalNodeLiteralPlacedCharge
    change (∑ i : Inactive v, ∑ l : Lower v, L.originalNodePlacedFrontierBellCharge node member split tr all advance ξ
      reports (originalPlacedTailReports v cap F) Q i l) = _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    exact (congrArg (fun R => L.originalNodePlacedFrontierBellCharge node member split tr all advance ξ
      R (originalPlacedTailReports v cap F) Q i l) hUse).trans
      ((congrArg (fun r => L.originalNodePlacedFrontierBellCharge node member split tr all advance ξ
        _ r Q i l) hReports).trans (congrArg (fun a => L.originalNodePlacedFrontierBellCharge node member split tr
          all advance ξ _ _ a i l) hCipher))
  have hReindex : ∑ x, src x = ∑ x, dest x := Fintype.sum_equiv E src dest hPoint
  have hAdaptive : (∑ x, dest x) = refMass Ω G := by
    let S := L.originalNodeAdaptiveUseReferenceSum node member split tr cap step next prior G
      (fun history records K => L.originalNodeAdaptivePlacedTailCharge node member split tr cap
        step next history records K all advance ξ)
    have hTotal : S = refMass Ω G :=
      L.originalNodeAdaptivePlacedReference_total node member split tr cap step next prior all outsideWires advance
        hApart hAll hNext hRetired ξ G
    suffices h : (∑ x, dest x) = S from h.trans hTotal
    exact sumAdaptiveHistory dest
  have hSource : (∑ raw : Path P start Rounds, ∑ q : Label v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : Inactive v, ∑ l : Lower v,
        L.originalNodeLiteralPlacedCharge node member split tr cap
          (NativePacketPathFields.adaptive P next start Rounds raw prior) q s d all advance ξ G i l) =
      ∑ x, src x := by
    exact (sumRawHistory src).symm
  exact hSource.trans (hReindex.trans hAdaptive)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


