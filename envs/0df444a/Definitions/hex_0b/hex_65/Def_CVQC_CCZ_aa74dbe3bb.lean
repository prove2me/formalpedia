-- Prove2me | Definitions.hex_0b.hex_65.Def_CVQC_CCZ_aa74dbe3bb
-- name    : CVQC_CCZ_aa74dbe3bb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:19:23.757947+00:00
-- url     : https://prove2.me/theorems/0b65db2f-1890-53cf-b301-7c0f82e9fc5f
-- title:
--   CCZ Native Original Node Guard Partition
-- statement:
--   - **CCZ Native Original Node Guard Partition.** The three literal guarded native paths of a fixed original node, indexed by the complete refined use and Bell labels. The node's original keys are used before any averaging.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeGuardPartition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeGuardPartition.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeGuardPartition.lean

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

import Definitions.hex_56.hex_f2.Def_CVQC_CCZ_1ed130f835



set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodePauliTapeEquiv
  nativeCCZOriginalLayerTapeEquiv originalDecoderInputPadTape

private abbrev Cuts := 14*10
private abbrev UseKeys (v : ℕ) := Fin 14 → OriginalUsePads v
private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

/-- The three literal guarded native paths of a fixed original node,
indexed by the complete refined use and Bell labels. The node's
original keys are used before any averaging. -/
noncomputable def originalNodeTapeGuards {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) : Prop :=
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks labels.1 p
  let t := originalNodeRetainedTapeEquiv π split tracks labels.1 labels.2 (p,s,d)
  let K := nodeSyndromeInputKeyEquiv v (u.2.1,s)
  (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tracks labels.1).passes 0 Cuts t.1 ∧
    originalNodeSyndromePasses π cap F K ∧
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π labels.2).passes 0 11 t.2.2.1

private theorem originalNodeTapeGuard_useResults {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (guard : originalNodeTapeGuards π split tracks cap F p s d labels) :
    (∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length) ∧
    ∀ i, decodeNativeUse split tracks π (originalNativeUseAux (p i)) (originalNativeUseKeys (p i))
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i) = some (labels.1 i) := by
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks labels.1 p
  let t := originalNodeRetainedTapeEquiv π split tracks labels.1 labels.2 (p,s,d)
  let F₁ := originalNodeFieldSuffix F 1
  have ht := originalNodeRetainedTape_readMasks π split tracks labels.1 labels.2 (p,s,d)
  have hm := originalNodePauliTapeEquiv_apply π split tracks labels.1 p s d
  dsimp only at hm ht
  have hKey : t.1 = u.1 := ht.1.trans (congrArg Prod.fst hm)
  have h : (nativeCCZOriginalLayerReadPath cap F₁ π split tracks labels.1).passes 0 Cuts t.1 := guard.1
  rw [hKey] at h
  exact (nativeCCZOriginalLayerReadPath_passes_decoders cap F₁ π split tracks labels.1 p).1 h

/-- A strict accepted native node has a complete clipped reply at
each original use cut. This condition follows from its physical guards. -/
theorem originalNodeTapeGuards_useWidth {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (guard : originalNodeTapeGuards π split tracks cap F p s d labels) :
    ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length :=
  (originalNodeTapeGuard_useResults π split tracks cap F p s d labels guard).1

private theorem originalNodeTapeGuard_bell {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (guard : originalNodeTapeGuards π split tracks cap F p s d (b,bell)) :
    let u := nativeCCZOriginalLayerTapeEquiv π split tracks b p
    let K := nodeSyndromeInputKeyEquiv v (u.2.1,s)
    let k := runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys K))
    ∀ g, decodeBell v π (k (decoderHData g)) (d g).1
      (originalDecoderClippedBell v cap (F.raw (143+g.val))) = some (bell g) := by
  intro u K k
  let t := originalNodeRetainedTapeEquiv π split tracks b bell (p,s,d)
  let F₃ := originalNodeFieldSuffix F 143
  let c := syndromeDataKeys (runSyndromeKeys K)
  let h := originalDecoderInputPadTape v (c,d)
  have ht := originalNodeRetainedTape_readMasks π split tracks b bell (p,s,d)
  have hm := originalNodePauliTapeEquiv_apply π split tracks b p s d
  dsimp only at hm ht
  have hK : interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) s = K :=
    (nodeSyndromeInputKeyEquiv_apply u.2.1 s).symm
  change interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v (nativeCCZOriginalLayerTapeEquiv π split tracks b p).2.1)
    s = K at hK
  rw [hK] at hm
  have hKey : t.2.2.1 = h.1 := ht.2.2.trans (congrArg (fun x => x.2.2.1) hm)
  have hD : h.1 = originalDecoderPadTape v (fun j => (k (decoderHData j),(d j).1)) :=
    congrArg Prod.fst (originalDecoderInputPadTape_apply c d)
  have hPass : (originalDecoderLiteralReadPath cap F₃ π bell).passes 0 11 t.2.2.1 := guard.2.2
  rw [hKey,hD] at hPass
  exact fun g => ((originalDecoderLiteralReadPath_passes cap F₃ π bell _).1 hPass g).2

/-- A passing original decoder guard supplies a full clipped Bell report. -/
theorem originalNodeTapeGuards_bellWidth {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (h : originalNodeTapeGuards π split tracks cap F p s d labels) :
    ∀ g : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw (143+g.val))).take cap).length := by
  let t := originalNodeRetainedTapeEquiv π split tracks labels.1 labels.2 (p,s,d)
  let F₃ := originalNodeFieldSuffix F 143
  let path := originalDecoderLiteralReadPath cap F₃ π labels.2
  obtain ⟨pair,hPair⟩ := (originalDecoderPadTape v).surjective t.2.2.1
  have ht : path.passes 0 11 t.2.2.1 := h.2.2
  rw [← hPair] at ht
  intro g
  have hDecoded := (originalDecoderLiteralReadPath_passes cap F₃ π labels.2 pair).1 ht g
  exact hDecoded.1

private theorem nativeUseLayerFeedbackWidth (v : ℕ) (q : Fin Cuts) :
    nativeUseLayerGroupWidth v q = nativeCCZUseFeedbackPackets (nativeUseLayerAddress q).2*(3*7^v) := by
  let i := (nativeUseLayerAddress q).2
  have h : (cczUseReadWord i).length = nativeCCZUseFeedbackPackets i := by
    clear_value i
    fin_cases i <;> rfl
  calc
    nativeUseLayerGroupWidth v q = nativeUseLayerGroupWidth v i := congrArg (NativeUseGroup.width v) (nativeUseLayerGroup_eq_local q)
    _ = (cczUseReadWord i).length*(3*7^v) := (cczUseReadWord_width v i).symm
    _ = nativeCCZUseFeedbackPackets i*(3*7^v) := congrArg (·*(3*7^v)) h

set_option backward.isDefEq.respectTransparency true in
/-- Every inspected reply in a passing node has its original verifier width. -/
theorem originalNodeTapeGuards_verifiedWidth {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (h : originalNodeTapeGuards π split tracks cap F p s d labels) :
    ∀ k : Fin cczDistillationNodeRounds, cczDistillationVerifiedWidth v k ≤ ((List.ofFn (F.raw k.val)).take cap).length := by
  intro k
  by_cases h0 : k.val = 0
  · rw [show k = ⟨0,by decide⟩ from Fin.ext h0,cczDistillationVerifiedWidth,cczDistillationRoundAt_encoder]
    exact Nat.zero_le _
  by_cases hWindow : k.val < 141
  · let q : Fin Cuts := ⟨k.val-1,by change k.val-1 < 140; omega⟩
    let i := nativeUseLayerAddress q
    have hAddress : (finProdFinEquiv i).val = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
    have hAt : 1+q.val = k.val := by change 1+(k.val-1) = k.val; omega
    have hk : k = useNodeRound i.1 i.2 := by
      apply Fin.ext
      change k.val = 1+(finProdFinEquiv (i.1,i.2)).val
      rw [show (i.1,i.2) = i from Prod.eta i,hAddress,hAt]
    have hRound : cczDistillationRoundAt (useNodeRound i.1 i.2) = .use i.1 i.2 := cczDistillationRoundAt_use i.1 i.2
    have hWidth : cczDistillationVerifiedWidth v k = nativeUseLayerGroupWidth v q := by
      rw [hk,cczDistillationVerifiedWidth,hRound]
      exact (nativeUseLayerFeedbackWidth v q).symm
    rw [hWidth,← hAt]
    exact originalNodeTapeGuards_useWidth π split tracks cap F p s d labels h q
  by_cases hSyn : k.val = 141
  · rw [show k = ⟨141,by decide⟩ from Fin.ext hSyn,cczDistillationVerifiedWidth,cczDistillationRoundAt_syndrome]
    exact h.2.1.1
  by_cases hDec : k.val = 142
  · rw [show k = ⟨142,by decide⟩ from Fin.ext hDec,cczDistillationVerifiedWidth,cczDistillationRoundAt_decoder]
    exact Nat.zero_le _
  have hBound : k.val < 154 := k.isLt
  let g : Fin 11 := ⟨k.val-143,by omega⟩
  have hk : k = originalNodeDecoderRound g := by
    apply Fin.ext
    change k.val = 143+(k.val-143)
    omega
  have hRound : cczDistillationRoundAt (originalNodeDecoderRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
  rw [hk,cczDistillationVerifiedWidth,hRound]
  exact originalNodeTapeGuards_bellWidth π split tracks cap F p s d labels h g

/-- A passing physical refinement with the original selected members
supplies the strict typed inputs of the same complete clipped reply node. -/
theorem originalNodeTapeGuards_literalInputs {v n depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (cap : ℕ) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) :
    let p := originalNodeUsePads node member tracks K child
    let check := originalNodeCheckKeys K
    let d := originalNodeDecoderKeys K
    let report := originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap)
    let tape := originalNodeRetainedTapeEquiv π split tracks b bell (p,check,d)
    originalNodeTapeGuards π split tracks cap F p check d (b,bell) →
    ∃ (last : RegisterKeys v 42) (scalar : ℂ),
      Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child report last scalar
        (originalNodeDecodedCandidates split tracks π order K child report.1)) ∧
      tape.2.2.2.2.2 = last ∘ firstCandidateAddress := by
  intro p check d report tape h
  obtain ⟨hRawUse,hRawSyn,hRawBell⟩ := originalNodePhysicalClippedRecords (v := v) cap F
  have hUseRaw := (originalNodeTapeGuard_useResults π split tracks cap F p check d (b,bell) h).2
  have hUse (i : Fin 14) : OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i)
      (report.1 i) (b i) := by
    have hx := hUseRaw i
    rw [hRawUse i] at hx
    unfold OriginalUseDecoded
    rw [← hMember i]
    exact hx
  let c := originalNodeDecodedCandidates split tracks π order K child report.1
  have hLabels : c = b := funext fun i => originalUseDecoded_subsingleton split tracks π i (order i) K
    (originalNodeUseInput K child i) (report.1 i)
    (originalUseDecodedCandidate_strict split tracks π i (order i) K (originalNodeUseInput K child i)
      (report.1 i) ⟨b i,hUse i⟩) (hUse i)
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks b p
  let S := originalNodeSyndromeKeys node member split tracks π K child b
  have hS : nodeSyndromeInputKeyEquiv v (u.2.1,check) = S :=
    (nodeSyndromeInputKeyEquiv_apply u.2.1 check).trans (originalNodePauliTape_syndromeKeys node member π split tracks b K child)
  have hSyn : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys S)) report.2.1 := by
    have hh := h.2.1.2
    change zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (nodeSyndromeInputKeyEquiv v (u.2.1,check))))
      (nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap (F.raw 141))) at hh
    rwa [hS,hRawSyn] at hh
  let key := runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys S))
  have hBell (g : Fin 11) : decodeBell v π (key (decoderHData g)) (d g).1 (report.2.2 g) = some (bell g) := by
    have hh := originalNodeTapeGuard_bell π split tracks cap F p check d b bell h g
    change decodeBell v π ((runThreeBlockCnotKeys outerDecoderGates
      (syndromeDataKeys (runSyndromeKeys (nodeSyndromeInputKeyEquiv v (u.2.1,check))))) (decoderHData g))
      (d g).1 (originalDecoderClippedBell v cap (F.raw (143+g.val))) = some (bell g) at hh
    rwa [hS,hRawBell g] at hh
  have hDecoded : decodeBellPairs v 11 π (fun g => key (decoderHData g)) (fun g => (d g).1) report.2.2 = some bell :=
    (decodeBellPairs_eq_some v 11 π _ _ _ _).mpr hBell
  obtain ⟨last,scalar,hLast,hKey⟩ := originalNodeRetainedTape_decrypt node member π split tracks b K child report.2.2 bell hDecoded
  have hLiteral : Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child report last scalar b) :=
    ⟨⟨hUse,hMember,hSyn,hLast⟩⟩
  exact ⟨last,scalar,Eq.mp (congrArg (fun z => Nonempty
    (OriginalNodeLiteralInputs node member split tracks π order K child report last scalar z)) hLabels.symm) hLiteral,hKey⟩

/-- The physical guards determine a unique joint clear refinement at
fixed literal raw replies and original node keys. Uniform averaging
may therefore sum over refinements without counting a raw event twice. -/
theorem originalNodeTapeGuards_unique {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    {a b : Labels}
    (ha : originalNodeTapeGuards π split tracks cap F p s d a)
    (hb : originalNodeTapeGuards π split tracks cap F p s d b) : a = b := by
  obtain ⟨a,α⟩ := a
  obtain ⟨b,β⟩ := b
  have h : a = b := funext fun i => Option.some.inj
    (((originalNodeTapeGuard_useResults π split tracks cap F p s d (a,α) ha).2 i).symm.trans
      ((originalNodeTapeGuard_useResults π split tracks cap F p s d (b,β) hb).2 i))
  subst b
  have h : α = β := funext fun j => Option.some.inj
    ((originalNodeTapeGuard_bell π split tracks cap F p s d a α ha j).symm.trans
      (originalNodeTapeGuard_bell π split tracks cap F p s d a β hb j))
  exact congrArg ((a,·)) h

/-- Partition any fixed original node replay contribution by its
unique compatible strict use and Bell labels. -/
theorem originalNodeTapeGuards_sum {v n : ℕ} {A : Type*} [AddCommMonoid A]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (x : A) :
    let G := originalNodeTapeGuards π split tracks cap F p s d
    (∑ labels : Labels, if G labels then x else 0) = if ∃ labels, G labels then x else 0 := by
  intro G
  classical
  by_cases h : ∃ labels, G labels
  · rw [if_pos h,Finset.sum_eq_single h.choose]
    · exact if_pos h.choose_spec
    · intro a _ hn
      exact if_neg (fun ha => hn (originalNodeTapeGuards_unique π split tracks cap F p s d ha h.choose_spec))
    · simp
  · rw [if_neg h,Finset.sum_eq_zero]
    intro a _
    exact if_neg (fun ha => h ⟨a,ha⟩)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


