-- Prove2me | Definitions.hex_7d.hex_20.Def_CVQC_CCZ_d5a2bc74b8
-- name    : CVQC_CCZ_d5a2bc74b8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:33:07.70162+00:00
-- url     : https://prove2.me/theorems/7d2097a7-7831-53ca-ab2a-d60e9e0624e5
-- title:
--   CCZ Root Block Disjoint
-- statement:
--   - **CCZ Root Block Disjoint.** After a root's leaf job, every later preparation in its original block is a Four auxiliary.
--   - **CCZ Native Original Node Retained Keys.** The whole original node pad tape, retaining the next node's actual three output keys and exposing the independent discarded key bank.
--   - **CCZ Native Original Node Input Tape.** The original independently prepared gadget pads not opened at this node. The chosen public member at each clock determines which endpoint is unused.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZRootBlockDisjoint](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRootBlockDisjoint.lean), [Lem_QSampVerif_CCZNativeOriginalNodeRetainedKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeRetainedKeys.lean), [Lem_QSampVerif_CCZNativeOriginalNodeInputTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeInputTape.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRootBlockDisjoint.lean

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

import Definitions.hex_7b.hex_2f.Def_CVQC_CCZ_997bf7e0df
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRootBlockDisjoint


set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval Distillation
open scoped Classical

private theorem cvqcPrivate1_ccz_block_rest_excludes_ccz (nodes : ℕ) :
    ∃ rest, gatePreparationJobs nodes true = .ccz :: rest ∧ PreparationTreeKind.ccz ∉ rest := by
  let rest := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten
  have hAux : PreparationTreeKind.ccz ∉ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    intro h
    obtain ⟨block,hBlock,hMember⟩ := List.mem_flatten.mp h
    exact (by decide : PreparationTreeKind.ccz ∉ cczDistillationNodeJobs)
      ((List.mem_replicate.mp hBlock).2 ▸ hMember)
  exact ⟨rest,rfl,by simpa only [rest,List.mem_append,not_or] using And.intro (by decide : PreparationTreeKind.ccz ∉ cczEvaluationJobs.tail) hAux⟩

private theorem cvqcPrivate1_ccz_is_first_inside (depth : ℕ) (before after : List PreparationTreeKind) (j : ℕ)
    (hStart : before.length ≤ j) (hEnd : j < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length)
    (hKind : (cczGlobalJobs depth before after)[j]? = some .ccz) : j = before.length := by
  let block := gatePreparationJobs (cczDistillationNodes depth) true
  change j < before.length+block.length at hEnd
  have hIndex : j-before.length < block.length := by omega
  have hLocal : block[j-before.length]? = some .ccz := by
    unfold cczGlobalJobs at hKind
    rw [List.append_assoc,List.getElem?_append_right hStart,List.getElem?_append_left hIndex] at hKind
    exact hKind
  obtain ⟨rest,hr,hNot⟩ := cvqcPrivate1_ccz_block_rest_excludes_ccz (cczDistillationNodes depth)
  change block = .ccz :: rest at hr
  rw [hr] at hLocal
  cases he : j-before.length with
  | zero => omega
  | succ i =>
    rw [he,List.getElem?_cons_succ] at hLocal
    exact (hNot (List.mem_of_getElem? hLocal)).elim

/-- After a root's leaf job, every later preparation in its original
block is a Four auxiliary. -/
theorem cczGlobalJob_nonCCZ_of_inside (depth : ℕ) (before after : List PreparationTreeKind)
    (j : Fin (cczGlobalJobs depth before after).length)
    (hStart : before.length < j.val)
    (hEnd : j.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length) :
    (cczGlobalJobs depth before after)[j] ≠ .ccz := by
  intro hKind
  have h : (cczGlobalJobs depth before after)[j.val]? = some .ccz :=
    (List.getElem?_eq_getElem j.isLt).trans (congrArg some hKind)
  exact (Nat.ne_of_gt hStart) (cvqcPrivate1_ccz_is_first_inside depth before after j.val hStart.le hEnd h)

private theorem cvqcPrivate1_ccz_position (jobs : List PreparationTreeKind) (j : Fin (cczRootJobIndices jobs).length) :
    jobs[(cczRootJobIndices jobs)[j]]? = some .ccz := by
  have hMem := List.getElem_mem (h := j.isLt)
  rcases List.mem_filter.mp hMem with ⟨hRange,hKind⟩
  have hc := List.mem_range.mp hRange
  rw [List.getD_eq_getElem _ _ hc,decide_eq_true_eq] at hKind
  change jobs[(cczRootJobIndices jobs)[j.val]]? = _
  rw [List.getElem?_eq_getElem hc,hKind]

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- Distinct root positions occupy separate gate intervals in the
original shared roster. -/
theorem NativeCCZRun.rootAt_intervals (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k) :
    let left := (R.rootAt j).before.length
    let right := (R.rootAt k).before.length
    let block := (gatePreparationJobs (cczDistillationNodes depth) true).length
    left+block ≤ right ∨ right+block ≤ left := by
  let J := R.rootAt j
  let K := R.rootAt k
  have hKindJ : (cczGlobalJobs depth K.before K.after)[J.before.length]? = some .ccz := by
    rw [← K.jobsEq,J.prefixLength]
    exact cvqcPrivate1_ccz_position R.jobs j
  have hKindK : (cczGlobalJobs depth J.before J.after)[K.before.length]? = some .ccz := by
    rw [← J.jobsEq,K.prefixLength]
    exact cvqcPrivate1_ccz_position R.jobs k
  have hNodup : (cczRootJobIndices R.jobs).Nodup := List.nodup_range.filter _
  have hStarts : J.before.length ≠ K.before.length := by
    intro h
    exact hNe (hNodup.injective_get ((J.prefixLength.symm.trans h).trans K.prefixLength))
  change J.before.length+_ ≤ K.before.length ∨ K.before.length+_ ≤ J.before.length
  rcases lt_or_gt_of_ne hStarts with hLt | hLt
  · left
    by_contra h
    exact hStarts (cvqcPrivate1_ccz_is_first_inside depth J.before J.after K.before.length hLt.le (Nat.lt_of_not_ge h) hKindK).symm
  · right
    by_contra h
    exact hStarts (cvqcPrivate1_ccz_is_first_inside depth K.before K.after J.before.length hLt.le (Nat.lt_of_not_ge h) hKindJ)

/-- The literal CCZ controller assigns each root a disjoint original
physical block, independently of the private selected members. -/
theorem NativeCCZRun.rootAt_disjoint (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k) :
    Disjoint (Set.range (R.rootAt j).layout.place) (Set.range (R.rootAt k).layout.place) := by
  let J := R.rootAt j
  let K := R.rootAt k
  exact J.layout.trees_disjoint_of_roster K.layout (K.jobsEq.symm.trans J.jobsEq)
    (K.rosterEq.trans J.rosterEq.symm) (R.rootAt_intervals j k hNe)

/-- The resource chart of a target CCZ ignores every different
completed Section 10 tree's physical packets. -/
theorem NativeCCZRun.rootAt_disjoint_frozen (j k : Fin (cczRootJobIndices R.jobs).length) (hNe : j ≠ k)
    (hDepth : 0 < depth) (state : NativeCCZKeyState v) :
    Disjoint (Set.range (R.rootAt j).layout.place)
      (targetFrozenCCZWires (R.rootAt k).layout hDepth (k.val*cczDistillationNodes depth) state) := by
  let J := R.rootAt j
  let K := R.rootAt k
  exact J.layout.tree_disjoint_frozen_of_roster K.layout (K.jobsEq.symm.trans J.jobsEq)
    (K.rosterEq.trans J.rosterEq.symm) (R.rootAt_intervals j k hNe) hDepth _ state

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeRetainedKeys


set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

attribute [local irreducible] originalNodeSyndromeKeys originalDecoderInputPadTape nativeCCZOriginalLayerTapeEquiv

variable {v depth : ℕ}

private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_BellTape (v : ℕ) := FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11
private abbrev cvqcPrivate2_UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate2_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate2_OriginalKeys (v : ℕ) :=
  (Fin 14 → OriginalUsePads v) × (SyndromeRegisters (Pad (Positions v)) × DecoderPairKeys v)

/-- The whole original node pad tape, retaining the next node's actual
three output keys and exposing the independent discarded key bank. -/
noncomputable def originalNodeRetainedTapeEquiv (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) :
    cvqcPrivate2_OriginalKeys v ≃ cvqcPrivate2_UseTape v × ((cvqcPrivate2_Word v × cvqcPrivate2_Word v) × (cvqcPrivate2_BellTape v ×
      (cvqcPrivate2_Lower v × ((OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3)))) :=
  (originalNodePauliTapeEquiv π split tr b).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
      ((Equiv.refl _).prodCongr (originalDecoderFinalActivePadTape π bell)))))

theorem originalNodeRetainedTapeEquiv_active (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (p : cvqcPrivate2_OriginalKeys v) :
    (originalNodeRetainedTapeEquiv π split tr b bell p).2.2.2.2.2 =
      (originalDecoderFinalActivePadTape π bell (originalNodePauliTapeEquiv π split tr b p).2.2.2.2).2 := by
  rfl

/-- The final pad split leaves all three consumed read tables in place. -/
theorem originalNodeRetainedTape_readMasks (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (p : cvqcPrivate2_OriginalKeys v) :
    let t := originalNodeRetainedTapeEquiv π split tr b bell p
    let s := originalNodePauliTapeEquiv π split tr b p
    t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ t.2.2.1 = s.2.2.1 :=
  ⟨rfl,rfl,rfl⟩

/-- Recover the original inputs from independent chronological fibers
by reversing the decoder, syndrome and use key updates. -/
theorem originalNodeRetainedTapeEquiv_symm (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (u : cvqcPrivate2_UseTape v) (s : cvqcPrivate2_Word v × cvqcPrivate2_Word v) (d : cvqcPrivate2_BellTape v) (r : cvqcPrivate2_Lower v)
    (i : OriginalDecoderInactiveSlot → Pad (Positions v)) (p : RegisterKeys v 3) :
    let last := (originalDecoderFinalActivePadTape π bell).symm (i,p)
    let pair := (originalDecoderInputPadTape v).symm (d,last)
    let syn := (nativeOriginalSyndromePadTape v).symm (s,pair.1)
    let use := (nodeSyndromeInputKeyEquiv v).symm syn
    let old := (nativeCCZOriginalLayerTapeEquiv π split tr b).symm (u,use.1,r)
    (originalNodeRetainedTapeEquiv π split tr b bell).symm (u,s,d,r,i,p) = (old,use.2,pair.2) := by
  intro last pair syn use old
  let E := nativeCCZOriginalLayerTapeEquiv π split tr b
  let C := originalDecoderInputPadTape v
  let L := originalDecoderFinalActivePadTape π bell
  let T := originalNodeRetainedTapeEquiv π split tr b bell
  have hUse : E old = (u,use.1,r) := E.apply_symm_apply _
  have hKey : interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v use.1) use.2 = syn :=
    (nodeSyndromeInputKeyEquiv_apply use.1 use.2).symm.trans
      ((nodeSyndromeInputKeyEquiv v).apply_symm_apply syn)
  have hSyn := nativeOriginalSyndromePadTape_symm (v := v) (s,pair.1)
  change (nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys syn)),
      syndromeDataKeys (runSyndromeKeys syn)) = (s,pair.1) at hSyn
  have hBell : C pair = (d,last) := C.apply_symm_apply _
  have hLast : L last = (i,p) := L.apply_symm_apply _
  have hTape := originalNodePauliTapeEquiv_apply π split tr b old use.2 pair.2
  dsimp only at hTape
  change originalNodePauliTapeEquiv π split tr b (old,use.2,pair.2) =
    ((E old).1,
      nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys
        (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v (E old).2.1) use.2))),
      (C (syndromeDataKeys (runSyndromeKeys (interleaveSyndromeKeys
        (nativeUseLayerSyndromeKeys v (E old).2.1) use.2)),pair.2)).1,
      (E old).2.2,
      (C (syndromeDataKeys (runSyndromeKeys (interleaveSyndromeKeys
        (nativeUseLayerSyndromeKeys v (E old).2.1) use.2)),pair.2)).2) at hTape
  have hs₁ : nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys syn)) = s := congrArg Prod.fst hSyn
  have hs₂ : syndromeDataKeys (runSyndromeKeys syn) = pair.1 := congrArg Prod.snd hSyn
  rw [hUse,hKey,hs₁,hs₂,Prod.eta pair,hBell] at hTape
  apply T.injective
  rw [T.apply_symm_apply]
  unfold T originalNodeRetainedTapeEquiv
  simp only [Equiv.trans_apply,hTape,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  change (u,s,d,r,i,p) = (u,s,d,r,L last)
  rw [hLast]

/-- Average the original joint pad tape with all guards still in the
integrand. The new coordinates expose the three chronological read
histories, everything retired at this node, and the original live
three-packet key supplied to its parent. -/
theorem originalNodeRetainedTape_average {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (f : cvqcPrivate2_OriginalKeys v → A) :
    let E := originalNodeRetainedTapeEquiv π split tr b bell
    let U := cvqcPrivate2_UseTape v
    let S := cvqcPrivate2_Word v × cvqcPrivate2_Word v
    let D := cvqcPrivate2_BellTape v
    let R := cvqcPrivate2_Lower v
    let I := OriginalDecoderInactiveSlot → Pad (Positions v)
    let L := RegisterKeys v 3
    (Fintype.card (cvqcPrivate2_OriginalKeys v) : ℂ)⁻¹ • (∑ p : cvqcPrivate2_OriginalKeys v, f p) =
      ((Fintype.card U : ℂ) * (Fintype.card S : ℂ) * (Fintype.card D : ℂ) * (Fintype.card R : ℂ) *
        (Fintype.card I : ℂ) * (Fintype.card L : ℂ))⁻¹ •
        ∑ u : U, ∑ s : S, ∑ d : D, ∑ r : R, ∑ i : I, ∑ l : L, f (E.symm (u,s,d,r,i,l)) := by
  intro E U S D R I L
  have h := Equiv.sum_comp E.symm f
  rw [← h,Fintype.card_congr E]
  dsimp only [U,S,D,R,I,L]
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_assoc]

attribute [local irreducible] originalNodeRetainedTapeEquiv originalDecoderFinalActivePadTape
  originalNodePauliTapeEquiv originalDecoderFinalKeys decoderFramePrefix

/-- The actual strict original terminal decoder table uses the same
parent input key extracted by the whole native node tape. -/
theorem originalNodeRetainedTape_decrypt (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)
    (raw : Fin 11 → BellRecord v) (bell : Fin 11 → BellLabel) :
    let key := runThreeBlockCnotKeys outerDecoderGates
      (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b)))
    let aux := originalNodeDecoderKeys K
    let tape := originalNodeRetainedTapeEquiv π split tr b bell
      (originalNodeUsePads node member tr K child,originalNodeCheckKeys K,aux)
    decodeBellPairs v 11 π (fun j => key (decoderHData j)) (fun j => (aux j).1) raw = some bell →
    ∃ (final : RegisterKeys v 42) (s : ℂ), decoderFramePrefix π aux raw key 11 = some (final,s) ∧
      tape.2.2.2.2.2 = final ∘ firstCandidateAddress := by
  intro key aux tape hDecode
  obtain ⟨s,hs⟩ := decoderFramePrefix_originalDecoderFinalKeys π key aux raw bell hDecode
  refine ⟨originalDecoderFinalKeys π (fun j => key j.val,fun j => (aux j).2) bell,s,hs,?_⟩
  let p := originalNodeUsePads node member tr K child
  let v₀ := nativeCCZOriginalLayerTapeEquiv π split tr b p
  let e := originalNodePauliTapeEquiv π split tr b
  let k := runSyndromeKeys (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v v₀.2.1) (originalNodeCheckKeys K))
  let out := originalDecoderInputPadTape v (syndromeDataKeys k,aux)
  have hTape := originalNodePauliTapeEquiv_apply π split tr b p (originalNodeCheckKeys K) aux
  change e (p,originalNodeCheckKeys K,aux) =
    (v₀.1,nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys k),out.1,v₀.2.2,out.2) at hTape
  have hAux : (e (p,originalNodeCheckKeys K,aux)).2.2.2.2 = out.2 :=
    congrArg (fun x => x.2.2.2.2) hTape
  have hActive := originalNodeRetainedTapeEquiv_active π split tr b bell (p,originalNodeCheckKeys K,aux)
  change tape.2.2.2.2.2 =
    (originalDecoderFinalActivePadTape π bell (e (p,originalNodeCheckKeys K,aux)).2.2.2.2).2 at hActive
  have hk : k = runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b) :=
    congrArg runSyndromeKeys (originalNodePauliTape_syndromeKeys node member π split tr b K child)
  have h := congrArg (fun a => (originalDecoderInputPadTape v (syndromeDataKeys a,aux)).2) hk
  change out.2 =
    (originalDecoderInputPadTape v (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b)),aux)).2 at h
  rw [originalDecoderInputPadTape_apply] at h
  change out.2 = (fun j => key j.val,fun j => (aux j).2) at h
  calc
    tape.2.2.2.2.2 = (originalDecoderFinalActivePadTape π bell (e (p,originalNodeCheckKeys K,aux)).2.2.2.2).2 := hActive
    _ = (originalDecoderFinalActivePadTape π bell out.2).2 := congrArg (fun a => (originalDecoderFinalActivePadTape π bell a).2) hAux
    _ = originalDecoderFinalKeys π out.2 bell ∘ firstCandidateAddress := originalDecoderFinalActivePadTape_key π out.2 bell
    _ = _ := congrArg (fun a => originalDecoderFinalKeys π a bell ∘ firstCandidateAddress) h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeInputTape


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open TrapCode CCZInjection Distillation GardenHose NativeFixedTranscript
open scoped Classical

/-- The original independently prepared gadget pads not opened at this node.
The chosen public member at each clock determines which endpoint is unused. -/
abbrev OriginalNodeUnopenedKeys (v : ℕ) :=
  Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Pad (Positions v)

/-- The pad variables actually used by the original 154-round node. -/
abbrev OriginalNodeOpenedKeys (v : ℕ) :=
  (Fin 14 → OriginalUsePads v) × (SyndromeRegisters (Pad (Positions v)) × DecoderPairKeys v)

private abbrev cvqcPrivate3_IncomingKeys (v : ℕ) := Fin 14 → RegisterKeys v 3
private abbrev cvqcPrivate3_FreshKeys (v : ℕ) := CCZNodeAuxPacket → Pad (Positions v)

private noncomputable def cvqcPrivate3_encodedOuterKeys (v : ℕ) : RegisterKeys v 42 ≃ RegisterKeys v 42 :=
  addressedCnotKeysEquiv id (threeBlockCNOTWord outerEncoderGates)

private theorem cvqcPrivate3_encodedOuterKeys_apply {v : ℕ} (key : RegisterKeys v 42) :
    cvqcPrivate3_encodedOuterKeys v key = runThreeBlockCnotKeys outerEncoderGates key :=
  (addressedCnotKeysEquiv_apply id _ key).trans (runThreeBlockCnotKeys_eq_word _ key).symm

attribute [local irreducible] cvqcPrivate3_encodedOuterKeys

private noncomputable def cvqcPrivate3_nodePhysicalKeys {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) :
    cvqcPrivate3_FreshKeys v × cvqcPrivate3_IncomingKeys v :=
  let un := (padComponents (Positions v))
  let use := key.1.1
  let outer := (cvqcPrivate3_encodedOuterKeys v).symm fun j =>
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    un ((use a.2).1 (useWire (a.1.natAdd 3)))
  let fresh (p : CCZNodeAuxPacket) : Pad (Positions v) := match p with
    | .inl (r,i) => outer (transversalAddress i r)
    | .inr (.inl (r,j)) => key.1.2.1.2 r j
    | .inr (.inr (.inl (r,j))) => key.1.2.1.1 r j
    | .inr (.inr (.inr (.inl (g,s)))) =>
      match CCZNodeAuxPacket.hadamardRoster.symm g with
      | .inl (i,h) => if s = 0 then un ((use i).2.1 h) else un ((use i).1 (useHadamardEndpoint h))
      | .inr j => if s = 0 then (key.1.2.2 j).1 else (key.1.2.2 j).2
    | .inr (.inr (.inr (.inr (.inl (i,g,(selection,half,t),s))))) =>
      if selection = member node i g then
        let j := tr.symm (t)
        let a := (use i).2.2 g
        if half then
          if s = 0 then un (a.firstLeft j) else un (a.firstRight j)
        else
          if s = 0 then un (a.secondLeft j) else un ((use i).1 (useControlledEndpoint g j))
      else key.2 i g ((half,t),s)
    | .inr (.inr (.inr (.inr (.inr (i,g,j))))) => un (((use i).2.2 g).lowerInput j)
  (fresh,fun i j => un ((use i).1 (useWire (j.castAdd 3))))

private theorem cvqcPrivate3_nodePhysicalKeys_outer {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) (r : Fin 3) (i : Fin 14) :
    (cvqcPrivate3_nodePhysicalKeys node member tr key).1 (CCZNodeAuxPacket.outer r i) =
      (cvqcPrivate3_encodedOuterKeys v).symm (fun j =>
        let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
        (padComponents (Positions v)) ((key.1.1 a.2).1 (useWire (a.1.natAdd 3)))) (transversalAddress i r) := by
  simp only [cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.outer]

private theorem cvqcPrivate3_nodePhysicalKeys_left {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : cvqcPrivate3_FreshKeys v × cvqcPrivate3_IncomingKeys v) :
    cvqcPrivate3_nodePhysicalKeys node member tr
      ((originalNodeUsePads node member tr key.1 key.2,originalNodeCheckKeys key.1,originalNodeDecoderKeys key.1),
        fun i g a => key.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2))) = key := by
  obtain ⟨K,child⟩ := key
  let p := originalNodeUsePads node member tr K child
  have hMagic (i : Fin 14) (j : Fin 3) :
      originalNodeUseInput K child i (j.castAdd 3) = child i j := by
    unfold originalNodeUseInput
    change (match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (finSumFinEquiv (.inl j)) with
      | .inl k => child i k
      | .inr k => _ ) = _
    rw [Equiv.symm_apply_apply]
  have hData (i : Fin 14) (j : Fin 3) :
      originalNodeUseInput K child i (j.natAdd 3) =
        runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i j) := by
    unfold originalNodeUseInput
    change (match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (finSumFinEquiv (.inr j)) with
      | .inl k => child i k
      | .inr k => _ ) = _
    rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · funext a
    rcases a with ⟨r,i⟩ | (⟨r,j⟩ | (⟨r,j⟩ | (⟨g,s⟩ | (⟨i,g,⟨selection,half,t⟩,s⟩ | ⟨i,g,j⟩))))
    · let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
      have h : (fun j => let a := E.symm j; (padComponents (Positions v))
          ((p a.2).1 (useWire (a.1.natAdd 3)))) = cvqcPrivate3_encodedOuterKeys v (originalNodeOuterKeys K) := by
        funext j
        change originalNativeUseKeys (p (E.symm j).2) (useWire ((E.symm j).1.natAdd 3)) = _
        dsimp only [p,originalNodeUsePads]
        rw [nodeUseOriginalPads_input,hData,cvqcPrivate3_encodedOuterKeys_apply]
        exact congrArg (runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)) (E.apply_symm_apply j)
      change (cvqcPrivate3_encodedOuterKeys v).symm _ (E (r,i)) = _
      rw [h,Equiv.symm_apply_apply]
      change K (CCZNodeAuxPacket.outer (E.symm (E (r,i))).1 (E.symm (E (r,i))).2) = _
      rw [E.symm_apply_apply]
      rfl
    · rfl
    · rfl
    · obtain ⟨g,rfl⟩ := CCZNodeAuxPacket.hadamardRoster.surjective g
      rcases g with ⟨i,g⟩ | g <;> fin_cases s <;>
        simp [cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.useH,CCZNodeAuxPacket.decoderH,CCZNodeAuxPacket.hadamard,
          originalNodeUsePads,nodeUseOriginalPads,useHadamardEndpoint,originalNodeDecoderKeys,Function.comp_def]
    · by_cases h : selection = member node i g
      · subst selection
        cases half <;> fin_cases s <;>
          simp [cvqcPrivate3_nodePhysicalKeys,originalNodeUsePads,nodeUseOriginalPads,useControlledEndpoint,
            CCZNodeAuxPacket.gadget,Function.comp_def]
      · have h' : (!(member node i g)) = selection := by
          cases hs : member node i g <;> cases selection <;> simp_all
        simp [cvqcPrivate3_nodePhysicalKeys,h,h',CCZNodeAuxPacket.gadget]
    · simp [cvqcPrivate3_nodePhysicalKeys,originalNodeUsePads,nodeUseOriginalPads,CCZNodeAuxPacket.lower]
  · funext i j
    change originalNativeUseKeys (p i) (useWire (j.castAdd 3)) = _
    dsimp only [p,originalNodeUsePads]
    rw [nodeUseOriginalPads_input,hMagic]

private theorem cvqcPrivate3_nodePhysicalKeys_right {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (key : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) :
    let q := cvqcPrivate3_nodePhysicalKeys node member tr key
    ((originalNodeUsePads node member tr q.1 q.2,originalNodeCheckKeys q.1,originalNodeDecoderKeys q.1),
      fun i g a => q.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2))) = key := by
  intro q
  let qEnd := key.1.1
  let unpack := padComponents (Positions v)
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  let k (j : Fin 42) :=
    let a := E.symm j
    unpack ((qEnd a.2).1 (useWire (a.1.natAdd 3)))
  have he : originalNodeOuterKeys q.1 = (cvqcPrivate3_encodedOuterKeys v).symm k := by
    funext j
    change (cvqcPrivate3_nodePhysicalKeys node member tr key).1 (CCZNodeAuxPacket.outer (E.symm j).1 (E.symm j).2) = _
    rw [cvqcPrivate3_nodePhysicalKeys_outer]
    change ((cvqcPrivate3_encodedOuterKeys v).symm k) (E (E.symm j)) = _
    rw [E.apply_symm_apply]
  have hc : runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) = k := by
    exact (cvqcPrivate3_encodedOuterKeys_apply (originalNodeOuterKeys q.1)).symm.trans
      ((congrArg (cvqcPrivate3_encodedOuterKeys v) he).trans ((cvqcPrivate3_encodedOuterKeys v).apply_symm_apply k))
  have hw (i : Fin 14) (j : Fin 6) : originalNodeUseInput q.1 q.2 i j = unpack ((qEnd i).1 (useWire j)) := by
    let F : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    obtain ⟨t,rfl⟩ := F.surjective j
    unfold originalNodeUseInput
    change (match F.symm (F t) with
      | .inl j => q.2 i j
      | .inr j => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) (transversalAddress i j)) =
      unpack ((qEnd i).1 (useWire (F t)))
    rw [F.symm_apply_apply]
    cases t with
    | inl j => rfl
    | inr j =>
      change runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys q.1) (E (j,i)) =
        unpack ((qEnd i).1 (useWire (j.natAdd 3)))
      rw [hc]
      unfold k
      rw [E.symm_apply_apply]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      apply Prod.ext
      · funext a
        rcases a with j | (h | ⟨g,j⟩)
        · exact (congrArg unpack.symm (hw i j)).trans (unpack.symm_apply_apply _)
        · simp [q,originalNodeUsePads,nodeUseOriginalPads,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.useH,
            CCZNodeAuxPacket.hadamard,useHadamardEndpoint,Function.comp_def]
        · simp [q,originalNodeUsePads,nodeUseOriginalPads,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.gadget,
            useControlledEndpoint,Function.comp_def]
      · apply Prod.ext
        · funext h
          simp [q,originalNodeUsePads,nodeUseOriginalPads,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.useH,
            CCZNodeAuxPacket.hadamard,Function.comp_def]
        · funext g
          apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
            simp [q,originalNodeUsePads,nodeUseOriginalPads,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.gadget,
              CCZNodeAuxPacket.lower,Function.comp_def]
    · apply Prod.ext
      · rfl
      · funext j
        apply Prod.ext <;>
          simp [q,originalNodeDecoderKeys,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.decoderH,CCZNodeAuxPacket.hadamard]
  · funext i g a
    have h : (!(member node i g)) ≠ member node i g := by cases member node i g <;> decide
    rcases a with ⟨⟨half,t⟩,s⟩
    simp [q,cvqcPrivate3_nodePhysicalKeys,CCZNodeAuxPacket.gadget,h]

/-- The entire original physical pad book decomposes into the pads
opened during this node and the retained original unopened member pads.
This includes the actual CNOT propagation of the 42 encoder keys. -/
noncomputable def originalNodeKeyTapeEquiv {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2) :
    (cvqcPrivate3_FreshKeys v × cvqcPrivate3_IncomingKeys v) ≃ OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v where
  toFun p := ((originalNodeUsePads node member tr p.1 p.2,originalNodeCheckKeys p.1,originalNodeDecoderKeys p.1),
    fun i g a => p.1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),a.1),a.2)))
  invFun := cvqcPrivate3_nodePhysicalKeys node member tr
  left_inv := cvqcPrivate3_nodePhysicalKeys_left node member tr
  right_inv := cvqcPrivate3_nodePhysicalKeys_right node member tr

theorem originalNodeKeyTapeEquiv_opened {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (tr : Fin 4 ≃ Bool × Fin 2)
    (p : OriginalNodeOpenedKeys v) (u : OriginalNodeUnopenedKeys v) :
    let q := (originalNodeKeyTapeEquiv node member tr).symm (p,u)
    (originalNodeUsePads node member tr q.1 q.2,originalNodeCheckKeys q.1,originalNodeDecoderKeys q.1) = p := by
  intro q
  exact congrArg Prod.fst ((originalNodeKeyTapeEquiv node member tr).apply_symm_apply (p,u))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


