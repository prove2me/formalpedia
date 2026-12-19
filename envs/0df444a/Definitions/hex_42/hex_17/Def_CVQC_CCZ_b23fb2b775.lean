-- Prove2me | Definitions.hex_42.hex_17.Def_CVQC_CCZ_b23fb2b775
-- name    : CVQC_CCZ_b23fb2b775
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:38:57.772971+00:00
-- url     : https://prove2.me/theorems/42176748-31a9-57bb-a853-610c720536b7
-- title:
--   CCZ Native Original Strict Replay
-- statement:
--   - **CCZ Native Original Strict Replay.** Read the decoded controls of each original invocation from its raw word and the live child keys.
--   - **CCZ Native Original Frontier Packet Set.** Every still-live original packet of the physical tree, including all the supplies prepared at its future nodes.
--   - **CCZ Native Original Tree Reports.** Every internal child is already present in the literal bottom-up ledger when its parent first consumes its retained magic state.
--   - **CCZ Native Original Tree Support.** The original child's flag follows the very same source address used for the retained packet input of one native invocation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalStrictReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictReplay.lean), [Lem_QSampVerif_CCZNativeOriginalFrontierPacketSet](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierPacketSet.lean), [Lem_QSampVerif_CCZNativeOriginalTreeReports](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTreeReports.lean), [Lem_QSampVerif_CCZNativeOriginalTreeSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTreeSupport.lean), [Lem_QSampVerif_CCZNativeOriginalFaultPropagation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFaultPropagation.lean), [Lem_QSampVerif_CCZNativeNodeTerminalWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeNodeTerminalWeight.lean), [Lem_QSampVerif_CCZNativePhysicalNodeWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePhysicalNodeWeight.lean), [Lem_QSampVerif_CCZNativeOriginalNodeModel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeModel.lean), [Lem_QSampVerif_CCZNativeOriginalTreeModel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTreeModel.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictReplay.lean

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

import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalStrictReplay


set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 19000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v)) (order : Fin 14 → Fin 3 → Bool)
variable (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)

/-- Read the decoded controls of each original invocation from its raw
word and the live child keys. -/
def originalNodeDecodedCandidates (raw : Fin 14 → UseBankReports v) : Fin 14 → UseDecodedRecord :=
  fun i => originalUseDecodedCandidate split tracks π i (order i) K (originalNodeUseInput K child i) (raw i)

/-- The selected members of the current node are determined by its raw
words and that node's own private orders. -/
def originalNodeDerivedMembers (raw : Fin 14 → UseBankReports v) : Fin 14 → Fin 3 → Bool :=
  fun i => orderedNativeUseMembers (useDecodedBit (originalNodeDecodedCandidates split tracks π order K child raw i).2.2) (order i)

theorem originalNodeDerivedMembers_at (raw : Fin 14 → UseBankReports v) (i : Fin 14) :
    originalNodeDerivedMembers split tracks π order K child raw i =
      orderedNativeUseMembers (useDecodedBit (originalNodeDecodedCandidates split tracks π order K child raw i).2.2) (order i) := rfl

/-- Configure the syndrome using only raw decisions already made within
this node. No later node needs to supply member decisions. -/
def originalNodeDerivedSyndrome (node : CCZTreeNode depth) (raw : Fin 14 → UseBankReports v) : RegisterKeys v 78 :=
  originalNodeSyndromeKeys node (fun _ => originalNodeDerivedMembers split tracks π order K child raw)
    split tracks π K child (originalNodeDecodedCandidates split tracks π order K child raw)

/-- Check the strict physical node outcome using the original prepared
keys and the live inputs, with every intermediate decision derived. -/
def OriginalNodeStrictReplayAt (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) : Prop :=
  OriginalStrictNodeReport split tracks π order K (originalNodeUseInput K child)
    (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw

/-- The deterministic retained record for an accepted original node. -/
def originalNodeStrictResult (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) :
    Option ((Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ) :=
  if OriginalNodeStrictReplayAt split tracks π order K child node raw then
    (decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeDerivedSyndrome split tracks π order K child node raw.1)))) 11).map
      (fun result => (originalNodeDerivedMembers split tracks π order K child raw.1,result.1,result.2))
  else none

theorem originalNodeStrictResult_isSome (node : CCZTreeNode depth) (raw : OriginalNodeRecords v) :
    (originalNodeStrictResult split tracks π order K child node raw).isSome = true ↔
      OriginalNodeStrictReplayAt split tracks π order K child node raw := by
  unfold originalNodeStrictResult
  split
  · rename_i pass
    simp only [Option.isSome_map]
    exact ⟨fun _ => pass,fun _ => pass.2.2⟩
  · rename_i fail
    simp [fail]

theorem originalNodeStrictResult_member (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (result : (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ)
    (h : originalNodeStrictResult split tracks π order K child node raw = some result) :
    result.1 = originalNodeDerivedMembers split tracks π order K child raw.1 := by
  unfold originalNodeStrictResult at h
  split at h
  · obtain ⟨z,_,he⟩ := Option.map_eq_some_iff.mp h
    have hMembers := congrArg (fun d : (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ => d.1) he
    exact hMembers.symm
  · contradiction

theorem originalNodeStrictReplay_mass (node : CCZTreeNode depth) :
    (∑ raw, if OriginalNodeStrictReplayAt split tracks π order K child node raw then
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw
      else 0) = 1 :=
  originalNodeRecordWeight_strict_total split tracks π order K (originalNodeUseInput K child)
    (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K)

attribute [local irreducible] originalUseDecodedCandidate

theorem originalNodeSyndromeKeys_eq_derived (node : CCZTreeNode depth) (raw : Fin 14 → UseBankReports v)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw) :
    originalNodeSyndromeKeys node members split tracks π K child
      (originalNodeDecodedCandidates split tracks π order K child raw) =
      originalNodeDerivedSyndrome split tracks π order K child node raw := by
  unfold originalNodeDerivedSyndrome originalNodeSyndromeKeys originalNodeUsePads
  rw [hMember]

theorem originalNodeStrictResult_resolved (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw.1)
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hDecode : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node members split tracks π K child
          (originalNodeDecodedCandidates split tracks π order K child raw.1))))) 11 = some (final,scalar)) :
    originalNodeStrictResult split tracks π order K child node raw = some (members node,final,scalar) := by
  have hS := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 members hMember
  unfold originalNodeStrictResult
  rw [if_pos hStrict,← hS,hDecode,Option.map_some,hMember]

/-- Once a raw outcome passes, its canonical replay has the same
chronological inputs and outputs under any public member table agreeing
with the node's decoded decisions. -/
theorem originalNodeStrictReplay_data (node : CCZTreeNode depth) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (members : CCZPublicMembers depth)
    (hMember : members node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    let syndrome := originalNodeSyndromeKeys node members split tracks π K child decoded
    (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) ∧
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys syndrome)) raw.2.1 ∧
    ∃ (final : RegisterKeys v 42) (scalar : ℂ),
      decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11 = some (final,scalar) := by
  intro decoded syndrome
  obtain ⟨hUse,hSyn,hDecoder⟩ := hStrict
  have hSame : syndrome = originalNodeDerivedSyndrome split tracks π order K child node raw.1 :=
    originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 members hMember
  have hDecodes (i : Fin 14) : OriginalUseDecoded split tracks π i (order i) K
      (originalNodeUseInput K child i) (raw.1 i) (decoded i) :=
    originalUseDecodedCandidate_strict split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (hUse i)
  refine ⟨hDecodes,?_,?_⟩
  · rw [hSame]
    exact hSyn
  · rw [hSame]
    let output : Option (RegisterKeys v 42 × ℂ) := decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeDerivedSyndrome split tracks π order K child node raw.1)))) 11
    have hSome : output.isSome = true := hDecoder
    change ∃ (final : RegisterKeys v 42) (scalar : ℂ), output = some (final,scalar)
    cases hOutput : output with
    | none => rw [hOutput] at hSome; contradiction
    | some z => exact ⟨z.1,z.2,rfl⟩

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierPacketSet


set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7200

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private def cvqcPrivate2_originalActiveSourcePackets {depth : ℕ} (member : CCZPublicMembers depth)
    (sources : Finset (MagicSource depth)) : Set (CCZTreePacket depth) :=
  {p | ∃ a ∈ sources, ∃ r, a.packet member r = p}

private def cvqcPrivate2_originalFutureSupplyPackets {depth : ℕ} (future : List (CCZTreeNode depth)) : Set (CCZTreePacket depth) :=
  {p | ∃ node ∈ future, ∃ a : CCZNodeAuxPacket, Sum.inr (node,a) = p}

/-- Every still-live original packet of the physical tree, including
all the supplies prepared at its future nodes. -/
noncomputable def originalCCZFrontierPackets {depth : ℕ} (member : CCZPublicMembers depth)
    (done future : List (CCZTreeNode depth)) : Set (CCZTreePacket depth) :=
  cvqcPrivate2_originalActiveSourcePackets member (cczLiveSources done) ∪ cvqcPrivate2_originalFutureSupplyPackets future

/-- The original packet set outside the next node's complete physical bank. -/
noncomputable def originalCCZOutsidePackets {depth : ℕ} (member : CCZPublicMembers depth)
    (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth) : Set (CCZTreePacket depth) :=
  cvqcPrivate2_originalActiveSourcePackets member (cczLiveSources done \ node.childSources) ∪ cvqcPrivate2_originalFutureSupplyPackets future

private theorem cvqcPrivate2_sourcePackets_split {depth : ℕ} (member : CCZPublicMembers depth)
    {a b : Finset (MagicSource depth)} (h : b ⊆ a) :
    cvqcPrivate2_originalActiveSourcePackets member a =
      cvqcPrivate2_originalActiveSourcePackets member b ∪ cvqcPrivate2_originalActiveSourcePackets member (a \ b) := by
  ext p
  constructor
  · rintro ⟨s,hs,r,hr⟩
    by_cases hb : s ∈ b
    · exact Or.inl ⟨s,hb,r,hr⟩
    · exact Or.inr ⟨s,Finset.mem_sdiff.mpr ⟨hs,hb⟩,r,hr⟩
  · rintro (⟨s,hs,r,hr⟩|⟨s,hs,r,hr⟩)
    · exact ⟨s,h hs,r,hr⟩
    · exact ⟨s,(Finset.mem_sdiff.mp hs).1,r,hr⟩

private theorem cvqcPrivate2_originalChildPackets_eq {depth : ℕ} (member : CCZPublicMembers depth) (node : CCZTreeNode depth) :
    cvqcPrivate2_originalActiveSourcePackets member node.childSources =
      Set.range (fun a : Fin 14 × Fin 3 => node.childPacket member a.1 a.2) := by
  ext p
  constructor
  · rintro ⟨s,hs,r,hr⟩
    obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hs
    exact ⟨(i,r),(node.childSource_packet member i r).symm.trans ((congrArg (MagicSource.packet member r) hi).trans hr)⟩
  · rintro ⟨⟨i,r⟩,h⟩
    exact ⟨node.childSource i,CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩,r,(node.childSource_packet member i r).trans h⟩

private theorem cvqcPrivate2_originalSourcePackets_parent {depth : ℕ} (member : CCZPublicMembers depth)
    (node : CCZTreeNode depth) (s : Finset (MagicSource depth)) :
    cvqcPrivate2_originalActiveSourcePackets member (insert (.inr node) s) =
      Set.range (node.retainedPacket member) ∪ cvqcPrivate2_originalActiveSourcePackets member s := by
  ext p
  constructor
  · rintro ⟨u,hu,r,h⟩
    rcases Finset.mem_insert.mp hu with h'|h'
    · subst u
      exact Or.inl ⟨r,h⟩
    · exact Or.inr ⟨u,h',r,h⟩
  · rintro (⟨r,h⟩|⟨u,hu,r,h⟩)
    · exact ⟨.inr node,Finset.mem_insert_self _ _,r,h⟩
    · exact ⟨u,Finset.mem_insert_of_mem hu,r,h⟩

/-- The original current full bank and the carried outside live packets
partition the physical frontier before the same original node. -/
theorem originalCCZFrontierPackets_cut {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    originalCCZFrontierPackets member done (node :: future) =
      node.honestNodePackets member ∪ originalCCZOutsidePackets member done future node := by
  have hOwned : cvqcPrivate2_originalFutureSupplyPackets (node :: future) =
      Set.range (fun a : CCZNodeAuxPacket => (Sum.inr (node,a) : CCZTreePacket depth)) ∪ cvqcPrivate2_originalFutureSupplyPackets future := by
    ext p
    constructor
    · rintro ⟨p',hp',a,h⟩
      rcases List.mem_cons.mp hp' with hp'|hp'
      · subst p'
        exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨p',hp',a,h⟩
    · rintro (⟨a,h⟩|⟨p',hp',a,h⟩)
      · exact ⟨node,List.mem_cons_self,_ ,h⟩
      · exact ⟨p',List.mem_cons_of_mem _ hp',a,h⟩
  unfold originalCCZFrontierPackets originalCCZOutsidePackets CCZTreeNode.honestNodePackets
  rw [cvqcPrivate2_sourcePackets_split member (cczLiveSources_contains_children hOrder),cvqcPrivate2_originalChildPackets_eq,hOwned]
  ext p
  simp only [Set.mem_union]
  tauto

/-- After the original node, the same outside packet set remains
active along with exactly its three surviving parent packets. -/
theorem originalCCZFrontierPackets_next {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    originalCCZFrontierPackets member (done ++ [node]) future =
      Set.range (node.retainedPacket member) ∪ originalCCZOutsidePackets member done future node := by
  unfold originalCCZFrontierPackets originalCCZOutsidePackets
  rw [cczLiveSources_next hOrder,cvqcPrivate2_originalSourcePackets_parent,Set.union_assoc]

/-- No live carried packet at a node lies in its original complete
physical bank. Both future supplies and unused live origins are
covered. -/
theorem originalCCZOutsidePackets_disjoint {depth : ℕ} (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Disjoint (originalCCZOutsidePackets member done future node) (node.honestNodePackets member) := by
  have hPair := List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))
  rw [Set.disjoint_left]
  intro p hp hNode
  rcases hp with ⟨s,hs,r,he⟩ | ⟨n,hn,a,he⟩
  · subst p
    obtain ⟨hLive,hOff⟩ := Finset.mem_sdiff.mp hs
    apply CCZTreeNode.magicSource_off_node member _ hOff r hNode
    intro he
    subst s
    exact (hPair.2.2 node (mem_cczLiveSources.mp hLive).1 node (by simp)).1 rfl
  · subst p
    obtain ⟨hne,hLate⟩ := (List.pairwise_cons.mp hPair.2.1).1 n hn
    exact CCZTreeNode.later_owned_not_mem member hne hLate a hNode

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReports


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

noncomputable section

/-- Every internal child is already present in the literal bottom-up
ledger when its parent first consumes its retained magic state. -/
theorem originalChildOrdinal_lt {depth : ℕ} {n u : CCZTreeNode depth} {i : Fin 14}
    (hChild : n.childSource i = .inr u) : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal n).val := by
  have hDepth := CCZTreeNode.childInternal_level hChild
  have hn : (cczTreeNodeOrdinal n).val < (cczTreeNodeOrder depth).length :=
    (cczTreeNodeOrdinal n).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  have hu : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrder depth).length :=
    (cczTreeNodeOrdinal u).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  by_contra hOrder
  rcases lt_or_eq_of_le (Nat.le_of_not_gt hOrder) with h | h
  · have hLevels := List.pairwise_iff_getElem.mp (cczTreeNodeOrder_bottomUp depth) _ _ hn hu h
    rw [cczTreeNodeOrdinal_at n,cczTreeNodeOrdinal_at u] at hLevels
    change u.1.val ≤ n.1.val at hLevels
    omega
  · have he := cczTreeNodeOrdinal_injective depth (Fin.ext h)
    subst u
    omega

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
variable (K : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
variable (order : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) (leaf : Fin (14^depth) → RegisterKeys v 3)

abbrev OriginalNodeResult (v : ℕ) := (Fin 14 → Fin 3 → Bool) × RegisterKeys v 42 × ℂ

private def cvqcPrivate3_readOriginalChild (n : CCZTreeNode depth)
    (earlier : ∀ q : CCZTreeNode depth, (cczTreeNodeOrdinal q).val < (cczTreeNodeOrdinal n).val → Option (OriginalNodeResult v))
    (i : Fin 14) : RegisterKeys v 3 :=
  match h : n.childSource i with
  | .inl j => leaf j
  | .inr q => (earlier q (originalChildOrdinal_lt h)).elim (leaf ⟨0,by positivity⟩)
      (fun result => result.2.1 ∘ firstCandidateAddress)

/-- Replay the private result at a node from the actual earlier child
records and this node's raw reports. -/
def originalTreeNodeResult (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) :
    Option (OriginalNodeResult v) :=
  originalNodeStrictResult split tracks π (order n) (K n)
    (cvqcPrivate3_readOriginalChild leaf n (fun q _ => originalTreeNodeResult raw q)) n (raw n)
termination_by (cczTreeNodeOrdinal n).val

/-- Extract the exact leaf or retained-child key rows used by the parent. -/
def originalTreeChildKeys (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) : Fin 14 → RegisterKeys v 3 :=
  cvqcPrivate3_readOriginalChild leaf n (fun q _ => originalTreeNodeResult split tracks π K order leaf raw q)

theorem originalTreeNodeResult_eq (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth) :
    originalTreeNodeResult split tracks π K order leaf raw n =
      originalNodeStrictResult split tracks π (order n) (K n) (originalTreeChildKeys split tracks π K order leaf raw n) n (raw n) := by
  conv_lhs => rw [originalTreeNodeResult]
  rfl

theorem originalTreeChildKeys_leaf (raw : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (i : Fin 14) (l : Fin (14^depth)) (h : n.childSource i = .inl l) :
    originalTreeChildKeys split tracks π K order leaf raw n i = leaf l := by
  unfold originalTreeChildKeys cvqcPrivate3_readOriginalChild
  split
  · rename_i j hj
    exact congrArg leaf (Sum.inl.inj (hj.symm.trans h))
  · rename_i q hq
    exact nomatch (h.symm.trans hq)

theorem originalTreeChildKeys_retained (raw : CCZTreeNode depth → OriginalNodeRecords v) (n q : CCZTreeNode depth)
    (i : Fin 14) (h : n.childSource i = .inr q) (answer : OriginalNodeResult v)
    (hAnswer : originalTreeNodeResult split tracks π K order leaf raw q = some answer) :
    originalTreeChildKeys split tracks π K order leaf raw n i = answer.2.1 ∘ firstCandidateAddress := by
  unfold originalTreeChildKeys cvqcPrivate3_readOriginalChild
  split
  · rename_i j hj
    exact nomatch (hj.symm.trans h)
  · rename_i q' hq
    have he := Sum.inr.inj (hq.symm.trans h)
    subst q'
    dsimp only
    rw [hAnswer]
    rfl

/-- Future raw reports cannot change the reply checks or keys of an
already completed node. -/
theorem originalTreeNodeResult_congr (left right : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (hRaw : ∀ q, (cczTreeNodeOrdinal q).val ≤ (cczTreeNodeOrdinal n).val → left q = right q) :
    originalTreeNodeResult split tracks π K order leaf left n = originalTreeNodeResult split tracks π K order leaf right n := by
  induction h : (cczTreeNodeOrdinal n).val using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rw [originalTreeNodeResult_eq,originalTreeNodeResult_eq,hRaw n le_rfl]
    have hChild : originalTreeChildKeys split tracks π K order leaf left n = originalTreeChildKeys split tracks π K order leaf right n := by
      funext i
      unfold originalTreeChildKeys cvqcPrivate3_readOriginalChild
      split
      · rfl
      · rename_i q hChild
        have hlt := originalChildOrdinal_lt hChild
        have hEq := ih _ (h ▸ hlt) q (fun u hu => hRaw u (hu.trans hlt.le)) rfl
        dsimp only
        rw [hEq]
    rw [hChild]

theorem originalTreeChildKeys_congr_prefix (left right : CCZTreeNode depth → OriginalNodeRecords v) (n : CCZTreeNode depth)
    (hRaw : ∀ q, (cczTreeNodeOrdinal q).val < (cczTreeNodeOrdinal n).val → left q = right q) :
    originalTreeChildKeys split tracks π K order leaf left n = originalTreeChildKeys split tracks π K order leaf right n := by
  funext i
  unfold originalTreeChildKeys cvqcPrivate3_readOriginalChild
  split
  · rfl
  · rename_i q hChild
    have hn := originalChildOrdinal_lt hChild
    have he := originalTreeNodeResult_congr split tracks π K order leaf left right q
      (fun u hu => hRaw u (hu.trans_lt hn))
    dsimp only
    rw [he]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSupport


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace QSampVerif.TriorthogonalCCZ

open scoped Classical

/-- The original child's flag follows the very same source address
used for the retained packet input of one native invocation. -/
def originalCCZChildFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (p : CCZTreeNode depth) (i : Fin 14) : Bool :=
  Sum.elim leaf node (p.childSource i)

private def cvqcPrivate4_originalCCZLevelFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (hle : level ≤ depth) (a : Fin (14^level)) : Bool :=
  if h : level < depth then node ⟨⟨level,h⟩,a⟩
  else leaf (Fin.cast (congrArg (14^·) (by omega : level = depth)) a)

private theorem cvqcPrivate4_originalCCZLevelFault_child {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level < depth)
    (a : Fin (14^level)) (i : Fin 14) :
    cvqcPrivate4_originalCCZLevelFault leaf node (level+1) (by omega) (cczTreeChildLevel level (a,i)) =
      originalCCZChildFault leaf node ⟨⟨level,h⟩,a⟩ i := by
  unfold cvqcPrivate4_originalCCZLevelFault originalCCZChildFault CCZTreeNode.childSource
  by_cases hc : level+1 < depth
  · rw [dif_pos hc]
    simp only [dif_pos hc,Sum.elim_inr]
    rfl
  · rw [dif_neg hc]
    simp only [dif_neg hc,Sum.elim_inl]
    rfl

private def cvqcPrivate4_originalCCZLevelFaultCount {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level ≤ depth) : ℕ :=
  ∑ a : Fin (14^level), if cvqcPrivate4_originalCCZLevelFault leaf node level h a then 1 else 0

private theorem cvqcPrivate4_originalCCZLevelFaultCount_child {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool) (level : ℕ) (h : level < depth)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card) :
    2 * cvqcPrivate4_originalCCZLevelFaultCount leaf node level (Nat.le_of_lt h) ≤
      cvqcPrivate4_originalCCZLevelFaultCount leaf node (level+1) (by omega) := by
  unfold cvqcPrivate4_originalCCZLevelFaultCount
  rw [Finset.mul_sum]
  let f (a : Fin (14^(level+1))) := if cvqcPrivate4_originalCCZLevelFault leaf node (level+1) (by omega) a then (1 : ℕ) else 0
  change _ ≤ ∑ a, f a
  rw [← (cczTreeChildLevel level).sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  have ha : cvqcPrivate4_originalCCZLevelFault leaf node level (Nat.le_of_lt h) a = node ⟨⟨level,h⟩,a⟩ := dif_pos h
  rw [ha]
  let p : CCZTreeNode depth := ⟨⟨level,h⟩,a⟩
  have hf (i : Fin 14) : f (cczTreeChildLevel level (a,i)) = if originalCCZChildFault leaf node p i then 1 else 0 :=
    congrArg (fun b : Bool => if b then 1 else 0) (cvqcPrivate4_originalCCZLevelFault_child leaf node level h a i)
  simp only [hf]
  change 2 * (if node p then 1 else 0) ≤ ∑ i, if originalCCZChildFault leaf node p i then 1 else 0
  by_cases hp : node p = true
  · simp only [hp,if_true,mul_one]
    rw [← Finset.card_filter]
    exact rule p hp
  · have hFalse : node p = false := Bool.eq_false_of_not_eq_true hp
    simp [hFalse]

/-- On the actual original bottom-up node roster, surviving plaintext
faults propagate only when two original child sources are bad. A bad
root therefore requires at least (2^d) bad original leaf copies. -/
theorem originalCCZRoot_badLeafBound {depth : ℕ} (hd : 0 < depth) (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card)
    (bad : node (cczTreeRoot hd) = true) :
    2^depth ≤ (Finset.univ.filter (fun i => leaf i = true)).card := by
  have step (level : ℕ) (h : level ≤ depth) :
      2^level ≤ cvqcPrivate4_originalCCZLevelFaultCount leaf node level h := by
    induction level with
    | zero =>
      unfold cvqcPrivate4_originalCCZLevelFaultCount cvqcPrivate4_originalCCZLevelFault
      simp only [hd,dif_pos]
      change 1 ≤ ∑ a : Fin 1, if node ⟨⟨0,hd⟩,a⟩ then 1 else 0
      rw [Fin.sum_univ_one]
      change 1 ≤ if node (cczTreeRoot hd) = true then 1 else 0
      simp only [bad,if_true,le_refl]
    | succ l ih =>
      have hh : l < depth := by omega
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (Nat.le_of_lt hh))).trans
        (cvqcPrivate4_originalCCZLevelFaultCount_child leaf node l hh rule)
  have h := step depth le_rfl
  unfold cvqcPrivate4_originalCCZLevelFaultCount cvqcPrivate4_originalCCZLevelFault at h
  simp only [Nat.lt_irrefl,Fin.cast_eq_self] at h
  rwa [Finset.card_filter]

/-- The first retained root on an accepting original branch is clean
when fewer than (2^d) original leaves are bad. -/
theorem originalCCZRoot_clean {depth : ℕ} (hd : 0 < depth) (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth → Bool)
    (rule : ∀ p : CCZTreeNode depth, node p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf node p i = true)).card)
    (hLeaves : (Finset.univ.filter (fun i => leaf i = true)).card < 2^depth) :
    node (cczTreeRoot hd) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  exact (not_le_of_gt hLeaves) (originalCCZRoot_badLeafBound hd leaf node rule h)

/-- The bad support among the original still-live leaf or retained sources. -/
noncomputable def originalCCZBadSources {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (fault : CCZTreeNode depth → Bool) (done : List (CCZTreeNode depth)) : Finset (MagicSource depth) :=
  (cczLiveSources done).filter (fun s => Sum.elim leaf fault s = true)

/-- An original bottom-up cut consumes exactly the bad live children
selected by this node. Its own flag adds only the newly retained triple. -/
theorem originalCCZBadSources_next {depth : ℕ} (leaf : Fin (14^depth) → Bool) (fault : CCZTreeNode depth → Bool)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    originalCCZBadSources leaf fault (done ++ [node]) =
      if fault node then insert (.inr node) (originalCCZBadSources leaf fault done \ node.childSources)
      else originalCCZBadSources leaf fault done \ node.childSources := by
  unfold originalCCZBadSources
  rw [cczLiveSources_next hOrder]
  ext s
  by_cases hs : s = Sum.inr node
  · subst s
    cases h : fault node <;> simp [h]
  · cases fault node <;> simp [hs,and_comm,and_left_comm,and_assoc]

/-- The number of flagged coordinates encountered by the native node
is the number of bad live sources it consumes in the original roster. -/
theorem originalCCZBadSources_childCount {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (fault : CCZTreeNode depth → Bool) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    (originalCCZBadSources leaf fault done ∩ node.childSources).card =
      (Finset.univ.filter (fun i => originalCCZChildFault leaf fault node i = true)).card := by
  let e := node.childSourceEmbedding
  let t := Finset.univ.filter (fun i => originalCCZChildFault leaf fault node i = true)
  have he : t.map e = originalCCZBadSources leaf fault done ∩ node.childSources := by
    ext s
    constructor
    · intro hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hs
      have hSource : e i ∈ node.childSources := CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨cczLiveSources_contains_children hOrder hSource,
        (Finset.mem_filter.mp hi).2⟩,hSource⟩
    · intro hs
      obtain ⟨hFlag,hSource⟩ := Finset.mem_inter.mp hs
      obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hSource
      refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
      change Sum.elim leaf fault (node.childSource i) = true
      rw [hi]
      exact (Finset.mem_filter.mp hFlag).2
  rw [← he,Finset.card_map]

/-- The completed original tree has empty bad live support under the
same strict leaf threshold and the two-child propagation rule. -/
theorem originalCCZBadSources_terminal {depth : ℕ} (hd : 0 < depth) (leaf : Fin (14^depth) → Bool)
    (fault : CCZTreeNode depth → Bool)
    (rule : ∀ p : CCZTreeNode depth, fault p = true →
      2 ≤ (Finset.univ.filter (fun i => originalCCZChildFault leaf fault p i = true)).card)
    (hLeaves : (Finset.univ.filter (fun i => leaf i = true)).card < 2^depth) :
    originalCCZBadSources leaf fault (cczTreeNodeOrder depth) = ∅ := by
  unfold originalCCZBadSources
  rw [cczLiveSources_root hd]
  simp [originalCCZRoot_clean hd leaf fault rule hLeaves]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFaultPropagation


set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

/-- The original chronological tree flags a retained parent exactly
when at least two of the fourteen physical inputs are flagged. -/
noncomputable def originalCCZPropagatedFault {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) : Bool :=
  decide (2 ≤ (Finset.univ.filter (fun i : Fin 14 =>
    (match _h : node.childSource i with
     | .inl j => leaf j
     | .inr child => originalCCZPropagatedFault leaf child) = true)).card)
termination_by (cczTreeNodeOrdinal node).val
decreasing_by all_goals exact CCZGlobalPreparationLayout.originalChildOrdinal_lt _h

/-- The actual propagated flag reads the same original live child
addresses as the physical frontier. -/
theorem originalCCZPropagatedFault_eq {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) :
    originalCCZPropagatedFault leaf node =
      decide (2 ≤ (Finset.univ.filter (fun i =>
        originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = true)).card) := by
  have hChild : (fun i : Fin 14 =>
      (match h : node.childSource i with
       | .inl j => leaf j
       | .inr child => originalCCZPropagatedFault leaf child)) =
      originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node := by
    funext i
    unfold originalCCZChildFault
    cases node.childSource i <;> rfl
  rw [originalCCZPropagatedFault]
  exact congrArg (fun f : Fin 14 → Bool => decide (2 ≤ (Finset.univ.filter (fun i => f i = true)).card)) hChild

/-- A below-threshold original node has a deterministic one-bad
description even when all its children are authenticated. -/
theorem originalCCZPropagatedFault_choose {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) (h : originalCCZPropagatedFault leaf node = false) :
    ∃ bad : Fin 14, ∀ i : Fin 14, i ≠ bad →
      originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false := by
  let children := Finset.univ.filter (fun i =>
    originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = true)
  have hc : children.card ≤ 1 := by
    rw [originalCCZPropagatedFault_eq] at h
    have h' : ¬ 2 ≤ children.card := of_decide_eq_false h
    omega
  by_cases hEmpty : children.Nonempty
  · obtain ⟨bad,hbad⟩ := hEmpty
    refine ⟨bad,fun i hi => ?_⟩
    by_contra! hTrue
    have hMem : i ∈ children := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false hTrue⟩
    exact hi ((Finset.card_le_one.mp hc) i hMem bad hbad)
  · refine ⟨0,fun i _ => ?_⟩
    by_contra! hTrue
    exact hEmpty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false hTrue⟩⟩

/-- With fewer than the original (2^{depth}) marked leaves, the
completed original physical frontier contains only the clean root. -/
theorem originalCCZPropagatedFault_terminal {depth : ℕ} (hDepth : 0 < depth)
    (leaf : Fin (14^depth) → Bool) (hLeaves : (Finset.univ.filter (fun i => leaf i = true)).card < 2^depth) :
    originalCCZBadSources leaf (originalCCZPropagatedFault leaf) (cczTreeNodeOrder depth) = ∅ := by
  apply originalCCZBadSources_terminal hDepth leaf (originalCCZPropagatedFault leaf) _ hLeaves
  intro node h
  rw [originalCCZPropagatedFault_eq] at h
  exact of_decide_eq_true h

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeNodeTerminalWeight


set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 4000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

/-- The independent final packets outside the selected authenticated
magic triple contribute their normalized column at the exact final keys. -/
def nativeTerminalWorkColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (work : RegisterBasis v 42) : ℂ :=
  let parts := selectedRegister firstCandidateAddress (Report v) work
  authenticatedMagicColumn π (final ∘ firstCandidateAddress) parts.1 * rest parts.2

theorem nativeTerminalWorkColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (hRest : ∑ s, ‖rest s‖ ^ 2 = 1) :
    ∑ work, ‖nativeTerminalWorkColumn π final rest work‖ ^ 2 = 1 := by
  let a := authenticatedMagicColumn π (final ∘ firstCandidateAddress)
  let f (p : RegisterBasis v 3 × (OutsideSelection firstCandidateAddress → Report v)) := ‖a p.1 * rest p.2‖^2
  change (∑ work, f (selectedRegister firstCandidateAddress (Report v) work)) = 1
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  simp only [f,norm_mul,mul_pow,← Finset.mul_sum,hRest,mul_one]
  exact authenticatedMagicColumn_weight π (final ∘ firstCandidateAddress)

noncomputable instance nativeTerminalUseFieldsFintype (v : ℕ) :
    Fintype ((UseBankReports v × (Fin 3 → Fin 2 → Report v)) × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) := by
  letI : Fintype (Fin 3 → GadgetMemberEndpoint 2 → Report v) := Pi.instFintype
  letI : Fintype (UseBankReports v × (Fin 3 → Fin 2 → Report v)) := instFintypeProd _ _
  exact instFintypeProd _ _

/-- Exact carried gain on one invocation's original measured, lower
and inactive packet words. -/
def nativeTerminalUseGain {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : OriginalUsePads v) (raw : UseBankReports v)
    (inactive : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (z : (UseBankReports v × (Fin 3 → Fin 2 → Report v)) × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) : ℂ :=
  if z.1.1 = raw then
    nativeAcceptedCoeff split tr π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw) z.1.2 *
      inactive z.2
  else 0

theorem nativeTerminalUseGain_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (pads : OriginalUsePads v) (raw : UseBankReports v)
    (inactive : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hInactive : ∑ a, ‖inactive a‖^2 = 1) :
    ∑ z, ‖nativeTerminalUseGain split tr π pads raw inactive z‖^2 =
      ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw) lower‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single raw]
  · unfold nativeTerminalUseGain
    simp only [if_true,norm_mul,mul_pow,← Finset.mul_sum,hInactive,mul_one]
  · intro y _ hy
    unfold nativeTerminalUseGain
    simp only [if_neg hy,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  · simp

/-- Product Born rule on a rectangular chart of all original packet
registers, retaining the original outside amplitude as a final factor. -/
theorem nativeNodeTerminalProduct_weight {X U T W : Type*} [Fintype X] [Fintype U] [Fintype T] [Fintype W]
    (chart : X ≃ ((Fin 14 → U) × T) × W) (useGain : Fin 14 → U → ℂ)
    (tail : T → ℂ) (outside : W → ℂ) :
    (∑ x, ‖(∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * outside (chart x).2‖ ^ 2) =
      (∏ i, ∑ u, ‖useGain i u‖ ^ 2) * (∑ t, ‖tail t‖ ^ 2) * ∑ w, ‖outside w‖ ^ 2 := by
  let mass (p : ((Fin 14 → U) × T) × W) :=
    ‖(∏ i, useGain i (p.1.1 i)) * tail p.1.2 * outside p.2‖ ^ 2
  change (∑ x, mass (chart x)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold mass
  simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum,← Finset.sum_mul]
  have h := (Fintype.prod_sum (fun i (u : U) => ‖useGain i u‖ ^ 2)).symm
  exact congrArg (fun a => a * (∑ t, ‖tail t‖ ^ 2) * ∑ w, ‖outside w‖ ^ 2) h

end
end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePhysicalNodeWeight


set_option autoImplicit false
set_option maxRecDepth 12800
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private noncomputable instance cvqcPrivate7_nativeNodeTailWorkFintype (v : ℕ) :
    Fintype (SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42)) := by
  letI : Fintype (Fin 11 → BellRecord v) := Pi.instFintype
  letI : Fintype (SyndromeRegisters (Report v)) := instFintypeProd _ _
  letI : Fintype ((Fin 11 → BellRecord v) × RegisterBasis v 42) := instFintypeProd _ _
  exact instFintypeProd _ _

private def cvqcPrivate7_nodeTailColumn (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (scalar syndromeCoeff : ℂ) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (r : SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42)) : ℂ :=
  if r.1 = syndrome ∧ r.2.1 = bell then
    scalar * syndromeCoeff * nativeTerminalWorkColumn π final rest r.2.2
  else 0

private theorem cvqcPrivate7_nodeTailColumn_weight (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (scalar syndromeCoeff : ℂ) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (hRest : ∑ s, ‖rest s‖ ^ 2 = 1) :
    (∑ r, ‖cvqcPrivate7_nodeTailColumn π final scalar syndromeCoeff syndrome bell rest r‖ ^ 2) = ‖scalar‖^2 * ‖syndromeCoeff‖^2 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single syndrome]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single bell]
    · simp only [cvqcPrivate7_nodeTailColumn,true_and,if_true,norm_mul,mul_pow,← Finset.mul_sum,nativeTerminalWorkColumn_weight π final rest hRest,mul_one]
    · intro b _ hb
      simp only [cvqcPrivate7_nodeTailColumn,true_and,if_neg hb,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    · simp
  · intro a _ ha
    simp only [cvqcPrivate7_nodeTailColumn,if_neg (not_and_of_not_left _ ha),norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  · simp

/-- Born weight of a complete strict original physical node branch.
Every discarded coordinate is summed exactly once, including the three
unmeasured pairs of lower outputs and the unused gadget alternatives. -/
theorem honestPlacedNode_branch_weight (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : HonestPlacedNodeReplay node member split tr π) (η : P.HonestOutsideNode node member → ℂ)
    (hInactive : ∀ i, ∑ a, ‖R.inactive i a‖^2 = 1) :
    let input := P.honestPlacedNodeInput node member split tr π R η
    let state := P.projectPlacedNode node member split tr R.useRaw R.syndromeRaw R.decoderRaw input
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys R.syndromeKeys))
      (zeroSyndromePads v) R.syndromeRaw
    bornWeight state =
      (∏ i, ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux (R.pads i)) (originalNativeUseKeys (R.pads i))
        (useBankRawRecord (R.useRaw i)) lower‖^2) * (‖R.decoderScalar‖^2 * ‖coeff‖^2) *
      (∑ r : AmbientPacketReference (P.fullBankPlace node member), ‖η (P.fullBankOutside node member r)‖^2) := by
  intro input state coeff
  let chosen (i : Fin 14) := useDecodedBit (R.decoded i).2.2
  let chart := P.fullNodeTerminalBasis node member split tr chosen R.order
  let outside := η ∘ P.nodeSpectatorOutside node member ∘ P.nodeMemorySpectators node member
  let discarded := P.orderedNodeDiscardedAmplitude node member split tr π R.pads R.decoded R.useRaw R.order R.inactive outside
  have hRetained := P.projectPlacedNode_honestSpectator node member split tr π R.initialKeys
    R.syndromeKeys R.decoderKeys R.pads R.decoded R.useRaw R.syndromeRaw R.decoderRaw R.order R.inactive
      (η ∘ P.nodeSpectatorOutside node member) R.decode_eq R.member_eq R.input_eq R.output_eq
      R.final R.decoderScalar R.accepted_eq
  change P.PlacedNodeRetainedOutput node member π R.syndromeKeys R.syndromeRaw R.decoderRaw
    R.final R.decoderScalar discarded state at hRetained
  obtain ⟨rest,hRest,hState⟩ := hRetained
  let useGain (i : Fin 14) := nativeTerminalUseGain split tr π (R.pads i) (R.useRaw i) (R.inactive i)
  let tail := cvqcPrivate7_nodeTailColumn π R.final R.decoderScalar coeff R.syndromeRaw R.decoderRaw rest
  let external := η ∘ P.fullBankOutside node member
  have hGain (i : Fin 14) (x : Qubits ambient) :
      orderedCCZGainColumn split tr i π (R.pads i) (R.decoded i) (R.useRaw i) (R.order i) (R.inactive i)
        (P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x)) = useGain i ((chart x).1.1 i) := by
    rw [P.orderedCCZGainColumn_nodeMemory node member split tr i π (R.pads i) (R.decoded i) (R.useRaw i) (R.order i)
      (R.inactive i) (R.member_eq i) x]
    change _ = useGain i ((P.fullNodeTerminalBasis node member split tr chosen R.order x).1.1 i)
    rw [P.fullNodeTerminalBasis_use,localTerminalUseBasis_apply]
    unfold orderedCCZGainColumn useGain nativeTerminalUseGain
    rw [orderedNativeUsePlace_basis]
    rfl
  have hOutside (x : Qubits ambient) : outside (P.nodeMemoryWord node member x) = external (chart x).2 := by
    change η (P.outsideNodeWord node member x) = η (P.fullBankOutside node member (chart x).2)
    exact congrArg η (P.fullNodeTerminalBasis_outside node member split tr chosen R.order x).symm
  have hPoint : state = fun x => (∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * external (chart x).2 := by
    funext x
    have hChart := P.fullNodeTerminalBasis_tail_readout node member split tr chosen R.order x R.member_eq
    change (chart x).1.2 = _ at hChart
    by_cases h : P.syndromeBasisReport node member x = R.syndromeRaw ∧
        ∀ g, P.decoderBasisBellReport node member g x = R.decoderRaw g
    · rw [hState x h.1 h.2,hChart]
      have hBell : (fun g => P.decoderBasisBellReport node member g x) = R.decoderRaw := funext h.2
      have hDisc : discarded (P.nodeMemoryWord node member x) =
          (∏ i, useGain i ((chart x).1.1 i)) * external (chart x).2 := by
        unfold discarded orderedNodeDiscardedAmplitude
        rw [hOutside]
        exact congrArg (fun c => c * external (chart x).2) (Finset.prod_congr rfl (fun i _ => hGain i x))
      have hKept (r : Fin 3) : P.decoderPacketReport x (node.retainedPacket member r) =
          P.decoderWorkingReport node member 11 x (firstCandidateAddress r) := by
        unfold decoderWorkingReport
        rw [node.decoderWorkingPackets_terminal]
      simp only [tail,cvqcPrivate7_nodeTailColumn,h.1,hBell,and_true,if_true,nativeTerminalWorkColumn,hDisc]
      change R.decoderScalar * ((authenticatedMagicColumn π (R.final ∘ firstCandidateAddress)
        (fun r => P.decoderPacketReport x (node.retainedPacket member r)) *
          ((_ * _) * coeff)) * _) = _
      have hKept' : (fun r => P.decoderPacketReport x (node.retainedPacket member r)) =
          ((selectedRegister firstCandidateAddress (Report v)) (P.decoderWorkingReport node member 11 x)).1 := funext hKept
      rw [hKept']
      ring
    · have hz := P.projectPlacedNode_zero_unless_reports node member split tr R.useRaw R.syndromeRaw R.decoderRaw input x h
      change state x = 0 at hz
      rw [hz,hChart]
      have hn : ¬ (P.syndromeBasisReport node member x = R.syndromeRaw ∧
          (fun g => P.decoderBasisBellReport node member g x) = R.decoderRaw) :=
        fun hN => h ⟨hN.1,congrFun hN.2⟩
      simp only [tail,cvqcPrivate7_nodeTailColumn,if_neg hn,zero_mul,mul_zero]
  rw [hPoint]
  change (∑ x : Qubits ambient, ‖(∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * external (chart x).2‖^2) = _
  rw [nativeNodeTerminalProduct_weight chart useGain tail external]
  rw [show ∑ r, ‖tail r‖^2 = ‖R.decoderScalar‖^2 * ‖coeff‖^2 from
    cvqcPrivate7_nodeTailColumn_weight π R.final R.decoderScalar coeff R.syndromeRaw R.decoderRaw rest hRest]
  have hu (i : Fin 14) := nativeTerminalUseGain_weight split tr π (R.pads i) (R.useRaw i) (R.inactive i) (hInactive i)
  exact congrArg (fun a => a * (‖R.decoderScalar‖^2 * ‖coeff‖^2) * _) (Finset.prod_congr rfl (fun i _ => hu i))

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeModel


set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 1800

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))

/-- The strict local inputs and decoder result determining one original
analytic node. -/
structure OriginalNodeReplayData (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord) where
  final : RegisterKeys v 42
  scalar : ℂ
  use_eq : ∀ i, let pads := originalNodeUsePads n member tracks aux keys i
    decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord (raw.1 i)) = some (decoded i)
  member_eq : ∀ i, member n i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i)
  decoder_eq : decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
      (originalNodeSyndromeKeys n member split tracks π aux keys decoded)))) 11 = some (final,scalar)

variable {split tracks π}
variable {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
variable {aux : CCZNodeAuxPacket → Pad (Positions v)} {keys : Fin 14 → RegisterKeys v 3}
variable {secret : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v} {decoded : Fin 14 → UseDecodedRecord}

namespace OriginalNodeReplayData

variable (data : OriginalNodeReplayData split tracks π node member aux keys secret raw decoded)

/-- The analytic replay of this exact original node. -/
def replay : HonestPlacedNodeReplay (v := v) node member split tracks π :=
  originalNodeReplay node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2 data.final data.scalar
    data.use_eq data.member_eq data.decoder_eq

private theorem cvqcPrivate8_prepared :
    PostFourBasicPads node member split tracks π data.replay aux ∧
      nativeControlledRootPadChart node member split tracks π data.replay aux ∧
      data.replay.inactive = originalNodeInactive node member π aux secret := by
  unfold replay
  exact ⟨originalNodeReplay_postFourBasic node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
    data.final data.scalar data.use_eq data.member_eq data.decoder_eq,
    originalNodeReplay_controlled node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
      data.final data.scalar data.use_eq data.member_eq data.decoder_eq,rfl⟩

theorem raw_fields : data.replay.useRaw = raw.1 ∧ data.replay.syndromeRaw = raw.2.1 ∧
    data.replay.decoderRaw = raw.2.2 ∧ data.replay.order = secret := ⟨rfl,rfl,rfl,rfl⟩

theorem final_fields : (data.replay.final,data.replay.decoderScalar) = (data.final,data.scalar) := rfl

theorem child (i : Fin 14) : childInitialKeys node member split tracks π data.replay i = keys i :=
  originalNodeReplay_child node member split tracks π aux keys decoded secret raw.1 raw.2.1 raw.2.2
    data.final data.scalar data.use_eq data.member_eq data.decoder_eq i

end OriginalNodeReplayData

/-- A tree replay uses the canonical original inputs and the decoded
controls of the same raw node record. -/
def OriginalNodeReplayMatches (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (raw : OriginalNodeRecords v)
    (model : HonestPlacedNodeReplay (v := v) n member split tracks π) : Prop :=
  ∃ data : OriginalNodeReplayData split tracks π n member aux keys secret raw
    (originalNodeDecodedCandidates split tracks π secret aux keys raw.1), model = data.replay

theorem OriginalNodeReplayMatches.prepared {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    PostFourBasicPads node member split tracks π model aux ∧ nativeControlledRootPadChart node member split tracks π model aux ∧
      model.inactive = originalNodeInactive node member π aux secret := by
  obtain ⟨data,rfl⟩ := h
  exact data.cvqcPrivate8_prepared

theorem OriginalNodeReplayMatches.members {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1 := by
  obtain ⟨data,_⟩ := h
  funext i
  exact (data.member_eq i).trans (originalNodeDerivedMembers_at split tracks π secret aux keys raw.1 i).symm

theorem OriginalNodeReplayMatches.child {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) (i : Fin 14) :
    childInitialKeys node member split tracks π model i = keys i := by
  obtain ⟨data,rfl⟩ := h
  exact data.child i

/-- Reuse a node's raw certificate under the identical child-key table
at a physical frontier. -/
theorem OriginalNodeReplayMatches.transport_child {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model)
    (children : Fin 14 → RegisterKeys v 3) (hChildren : ∀ i, childInitialKeys node member split tracks π model i = children i) :
    OriginalNodeReplayMatches split tracks π node member aux children secret raw model := by
  have he : keys = children := funext fun i => (h.child i).symm.trans (hChildren i)
  exact Eq.mp (congrArg (fun inputs => OriginalNodeReplayMatches split tracks π node member aux inputs secret raw model) he) h

/-- The strict raw decoder produces the retained pads and scalar of
the certified original model. -/
theorem OriginalNodeReplayMatches.decode_eq {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) :
    let decoded := originalNodeDecodedCandidates split tracks π secret aux keys raw.1
    decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11 =
      some (model.final,model.decoderScalar) := by
  intro decoded
  obtain ⟨data,hModel⟩ := h
  have hFinal := (congrArg (fun (m : HonestPlacedNodeReplay (v := v) node member split tracks π) => (m.final,m.decoderScalar)) hModel).trans data.final_fields
  exact data.decoder_eq.trans (congrArg some hFinal.symm)

/-- The inactive member of an original replay is the physical column
of the untouched prepared member at each original gadget address. -/
theorem OriginalNodeReplayMatches.placedInactive {ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    {model : HonestPlacedNodeReplay (v := v) node member split tracks π}
    (h : OriginalNodeReplayMatches split tracks π node member aux keys secret raw model) (i : Fin 14) (x : QAlgorithms.Qubits ambient) :
    model.inactive i (P.placedInactiveAux node member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember node π aux i g (!(member node i g)) (model.order i g) x := by
  obtain ⟨data,rfl⟩ := h
  rfl

private theorem cvqcPrivate8_originalNode_use_eq
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i)) :
    ∀ i, let pads := originalNodeUsePads node member tracks aux keys i
      decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord (raw.1 i)) = some (decoded i) := by
  intro i
  dsimp only
  rw [originalNodeUsePads,hMember i]
  exact hUse i

private theorem OriginalNodeReplayData.cvqcPrivate8_model_exists
    (data : OriginalNodeReplayData split tracks π node member aux keys secret raw
      (originalNodeDecodedCandidates split tracks π secret aux keys raw.1))
    (hResult : originalNodeStrictResult split tracks π secret aux keys node raw = some (member node,data.final,data.scalar)) :
    ∃ model : HonestPlacedNodeReplay (v := v) node member split tracks π,
      originalNodeStrictResult split tracks π secret aux keys node raw = some (member node,model.final,model.decoderScalar) ∧
      model.useRaw = raw.1 ∧ model.syndromeRaw = raw.2.1 ∧ model.decoderRaw = raw.2.2 ∧ model.order = secret ∧
      (∀ i, childInitialKeys node member split tracks π model i = keys i) ∧
      OriginalNodeReplayMatches split tracks π node member aux keys secret raw model := by
  have hFields := data.raw_fields
  have he := congrArg (fun out : RegisterKeys v 42 × ℂ => some (member node,out)) data.final_fields.symm
  exact ⟨data.replay,hResult.trans he,hFields.1,hFields.2.1,hFields.2.2.1,hFields.2.2.2,data.child,⟨data,rfl⟩⟩

attribute [local irreducible] originalUseDecodedCandidate

theorem originalNodeStrict_use {n : CCZTreeNode depth}
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys n raw) (i : Fin 14) :
    OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i)
      (originalNodeDecodedCandidates split tracks π secret aux keys raw.1 i) := by
  unfold originalNodeDecodedCandidates
  exact originalUseDecodedCandidate_strict split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (hStrict.1 i)

private theorem cvqcPrivate8_originalNodeStrict_decoderSome
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π secret aux keys raw.1
    (decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11).isSome = true := by
  intro decoded
  let run (syndrome : RegisterKeys v 78) := decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11
  have hSyndrome := originalNodeSyndromeKeys_eq_derived split tracks π secret aux keys node raw.1 member hMember
  exact (congrArg (fun syndrome => (run syndrome).isSome) hSyndrome).trans hStrict.2.2

private theorem cvqcPrivate8_originalNodeStrict_passedDecoder (out : Option (RegisterKeys v 42 × ℂ)) (h : out.isSome = true) :
    ∃ (final : RegisterKeys v 42) (scalar : ℂ), out = some (final,scalar) := by
  obtain ⟨⟨final,scalar⟩,hOut⟩ := Option.isSome_iff_exists.mp h
  exact ⟨final,scalar,hOut⟩

theorem originalNodeStrict_members
    (hMember : member node = originalNodeDerivedMembers split tracks π secret aux keys raw.1) (i : Fin 14) :
    member node i = orderedNativeUseMembers
      (useDecodedBit (originalNodeDecodedCandidates split tracks π secret aux keys raw.1 i).2.2) (secret i) :=
  (congrFun hMember i).trans (originalNodeDerivedMembers_at split tracks π secret aux keys raw.1 i)

private theorem cvqcPrivate8_originalNodeReplayData_of_inputs
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (secret i) aux (originalNodeUseInput aux keys i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (secret i))
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys aux) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π aux keys decoded)))) 11 = some (final,scalar)) :
    Nonempty (OriginalNodeReplayData split tracks π node member aux keys secret raw decoded) :=
  ⟨⟨final,scalar,cvqcPrivate8_originalNode_use_eq hUse hMember,hMember,hDecoder⟩⟩

/-- Construct one analytic node from its accepted raw word. This keeps
its actual decoder result and the child-key inputs available to the
physical frontier proof. -/
theorem originalNodeModel_fromStrict (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (n : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (aux : CCZNodeAuxPacket → Pad (Positions v)) (keys : Fin 14 → RegisterKeys v 3)
    (secret : Fin 14 → Fin 3 → Bool) (r : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π secret aux keys n r)
    (hMember : member n = originalNodeDerivedMembers split tracks π secret aux keys r.1) :
    ∃ model : HonestPlacedNodeReplay (v := v) n member split tracks π,
      originalNodeStrictResult split tracks π secret aux keys n r = some (member n,model.final,model.decoderScalar) ∧
      model.useRaw = r.1 ∧ model.syndromeRaw = r.2.1 ∧ model.decoderRaw = r.2.2 ∧ model.order = secret ∧
      (∀ i, childInitialKeys n member split tracks π model i = keys i) ∧
      OriginalNodeReplayMatches split tracks π n member aux keys secret r model := by
  have hOutput := cvqcPrivate8_originalNodeStrict_decoderSome hStrict hMember
  obtain ⟨final,scalar,hDecoder⟩ := cvqcPrivate8_originalNodeStrict_passedDecoder _ hOutput
  have hExists := cvqcPrivate8_originalNodeReplayData_of_inputs (originalNodeStrict_use hStrict) (originalNodeStrict_members hMember)
    final scalar hDecoder
  let data := Classical.choice hExists
  have hResult := originalNodeStrictResult_resolved split tracks π secret aux keys n r hStrict member hMember
    data.final data.scalar data.decoder_eq
  exact data.cvqcPrivate8_model_exists hResult

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTreeModel


set_option autoImplicit false
set_option maxHeartbeats 170000

set_option maxRecDepth 10000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeStrictResult originalNodeDecodedCandidates originalUseDecodedCandidate

noncomputable section

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
variable (K : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
variable (order : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) (leaf : Fin (14^depth) → RegisterKeys v 3)

/-- A strict report family has one accepted original private record at
each node, with the earlier retained keys used exactly once as inputs. -/
def OriginalTreeStrict (raw : CCZTreeNode depth → OriginalNodeRecords v) : Prop :=
  ∀ n, (originalTreeNodeResult split tracks π K order leaf raw n).isSome = true

/-- Build the analytic tree model directly from the strict original
records. Each parent uses the keys that its children actually retained. -/
theorem originalTreeModel_fromStrict (raw : CCZTreeNode depth → OriginalNodeRecords v)
    (hValid : OriginalTreeStrict split tracks π K order leaf raw) :
    ∃ (member : CCZPublicMembers depth) (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
      (∀ n, originalTreeNodeResult split tracks π K order leaf raw n = some (member n,(model n).final,(model n).decoderScalar)) ∧
      (∀ n, (model n).useRaw = (raw n).1 ∧ (model n).syndromeRaw = (raw n).2.1 ∧ (model n).decoderRaw = (raw n).2.2 ∧
        (model n).order = order n) ∧
      (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) ∧
      ∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n) (order n) (raw n) (model n) := by
  let answer (n : CCZTreeNode depth) : OriginalNodeResult v :=
    (originalTreeNodeResult split tracks π K order leaf raw n).get (hValid n)
  have hAnswer (n : CCZTreeNode depth) : originalTreeNodeResult split tracks π K order leaf raw n = some (answer n) :=
    (Option.some_get (hValid n)).symm
  let member : CCZPublicMembers depth := fun n => (answer n).1
  let child := originalTreeChildKeys split tracks π K order leaf raw
  have hStrict (n : CCZTreeNode depth) : OriginalNodeStrictReplayAt split tracks π (order n) (K n) (child n) n (raw n) := by
    apply (originalNodeStrictResult_isSome split tracks π (order n) (K n) (child n) n (raw n)).mp
    rw [← originalTreeNodeResult_eq split tracks π K order leaf raw n]
    exact hValid n
  have hMember (n : CCZTreeNode depth) : member n = originalNodeDerivedMembers split tracks π (order n) (K n) (child n) (raw n).1 := by
    have h := (originalTreeNodeResult_eq split tracks π K order leaf raw n).symm.trans (hAnswer n)
    exact originalNodeStrictResult_member split tracks π (order n) (K n) (child n) n (raw n) (answer n) h
  have hAt (n : CCZTreeNode depth) :
      ∃ model : HonestPlacedNodeReplay (v := v) n member split tracks π,
        originalTreeNodeResult split tracks π K order leaf raw n = some (member n,model.final,model.decoderScalar) ∧
        model.useRaw = (raw n).1 ∧ model.syndromeRaw = (raw n).2.1 ∧ model.decoderRaw = (raw n).2.2 ∧ model.order = order n ∧
        (∀ i, childInitialKeys n member split tracks π model i = child n i) ∧
        OriginalNodeReplayMatches split tracks π n member (K n) (child n) (order n) (raw n) model := by
    rw [originalTreeNodeResult_eq]
    exact originalNodeModel_fromStrict split tracks π n member (K n) (child n) (order n) (raw n) (hStrict n) (hMember n)
  choose model hModel using hAt
  refine ⟨member,model,fun n => (hModel n).1,fun n => ⟨(hModel n).2.1,(hModel n).2.2.1,(hModel n).2.2.2.1,(hModel n).2.2.2.2.1⟩,?_,
    fun n => (hModel n).2.2.2.2.2.2⟩
  intro n i
  rw [(hModel n).2.2.2.2.2.1 i]
  cases h : n.childSource i with
  | inl l => exact originalTreeChildKeys_leaf split tracks π K order leaf raw n i l h
  | inr q => exact originalTreeChildKeys_retained split tracks π K order leaf raw n q i h _ (hModel q).1

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


