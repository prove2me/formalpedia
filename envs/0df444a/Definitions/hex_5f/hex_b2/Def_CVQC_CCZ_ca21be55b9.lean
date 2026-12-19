-- Prove2me | Definitions.hex_5f.hex_b2.Def_CVQC_CCZ_ca21be55b9
-- name    : CVQC_CCZ_ca21be55b9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:17:14.776781+00:00
-- url     : https://prove2.me/theorems/5fb21af8-8197-5d93-b045-d14b809c713e
-- title:
--   CCZ Native Original Arbitrary Frontier
-- statement:
--   - **CCZ Native Original Arbitrary Frontier.** A live leaf or retained parent column on its original three physical packets. The column can be arbitrary.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier.lean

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

import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7



set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12600

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (member : CCZPublicMembers depth)

/-- A live leaf or retained parent column on its original three
physical packets. The column can be arbitrary. -/
def originalArbitrarySourceColumn
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (s : MagicSource depth) : QState ambient :=
  fun x => column s (fun r => P.decoderPacketReport x (s.packet member r))

variable (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
  (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)

/-- The original prepared auxiliaries of a later node depend only on
the physical packets that node owns. -/
private theorem originalAuxRootColumn_owned (node : CCZTreeNode depth) (job : CCZPreparedAuxJob)
    (x y : Qubits ambient)
    (h : ∀ (a : CCZNodeAuxPacket) (j : Fin (3*7^v)), x (P.place (.inr (node,a),j)) = y (P.place (.inr (node,a),j))) :
    P.auxRootColumn gates reports hDigits hSlots node job x =
      P.auxRootColumn gates reports hDigits hSlots node job y := by
  let A := auxRoot (before := before) (after := after) node job
  let F := P.fourRosterReplay gates reports hDigits hSlots
  unfold auxRootColumn forestColumn
  apply congrArg (F.preparedLeaf A.1 A.2)
  have hRead : P.auxRootWord node job x = P.auxRootWord node job y := by
    funext q
    obtain ⟨⟨r,p⟩,rfl⟩ := (job.kind.flattenedResource v).surjective q
    simp only [P.auxRootWord_packet]
    exact h (job.nodePacket r) (finProdFinEquiv p)
  apply congrArg (fun z => (bitsEquiv _).symm z)
  funext q
  let e := finCongr (congrArg (fun k => k.resourceRows v)
    (auxJob_kind (before := before) (after := after) node job).symm)
  obtain ⟨r,rfl⟩ := e.surjective q
  exact congrFun hRead r

/-- The actual product of every live source, the original unopened
auxiliaries, and the single joint past and outside amplitude. -/
def originalArbitraryFrontier
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ ext : QState ambient) : QState ambient := fun x =>
  (∏ s ∈ cczLiveSources done, P.originalArbitrarySourceColumn member column s x) *
    ((future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j x)).prod *
      (ρ x * ext x))

/-- With the exterior factored out, this tree's live packet product
depends only on its own original physical placement. -/
theorem originalArbitraryFrontier_owned
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (x y : Qubits ambient) (agree : ∀ a, a ∈ Set.range P.place → x a = y a) :
    P.originalArbitraryFrontier member gates reports hDigits hSlots column done future 1 1 x =
      P.originalArbitraryFrontier member gates reports hDigits hSlots column done future 1 1 y := by
  have hSource : (∏ s ∈ cczLiveSources done, P.originalArbitrarySourceColumn member column s x) =
      ∏ s ∈ cczLiveSources done, P.originalArbitrarySourceColumn member column s y := by
    apply Finset.prod_congr rfl
    intro s _
    apply congrArg (column s)
    funext r p
    apply congrArg packetBit
    exact agree _ ⟨(s.packet member r,finProdFinEquiv p),rfl⟩
  have hAux : (future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j x)).prod =
      (future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j y)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro node _
    apply Finset.prod_congr rfl
    intro job _
    exact P.originalAuxRootColumn_owned gates reports hDigits hSlots node job x y
      (fun p r => agree _ ⟨(.inr (node,p),r),rfl⟩)
  simp only [originalArbitraryFrontier,hSource,hAux,Pi.one_apply]

/-- The initial physical frontier contains every selected original
leaf and auxiliary exactly once, in the original tree order. -/
theorem originalArbitraryFrontier_initial
    (columns : ∀ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth) →
        (Fin ((cczGlobalJobs depth before after)[j].resourceRows v) → ZMod 2) → ℂ)
    (parent : CCZTreeNode depth → RegisterBasis v 3 → ℂ) (outside : QState ambient) (x : Qubits ambient) :
    P.originalArbitraryFrontier member gates reports hDigits hSlots
      (Sum.elim (originalCCZLeafPacketColumn columns) parent) [] (cczTreeNodeOrder depth) (fun _ => 1) outside x =
      ((∏ leaf : Fin (14^depth), originalCCZLeafPacketColumn columns leaf
        (fun r => P.decoderPacketReport x (.inl (leaf,r)))) *
        ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node job x) *
        outside x := by
  have hNodes : (cczTreeNodeOrder depth).toFinset = Finset.univ := by
    ext n
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cczTreeNodeOrder_mem n
  unfold originalArbitraryFrontier
  rw [cczLiveSources_nil,Finset.prod_map,← List.prod_toFinset _ (cczTreeNodeOrder_nodup depth),hNodes,one_mul]
  rw [← mul_assoc]
  rfl

/-- The remaining physical amplitude after extracting the current
node's fourteen children and its prepared auxiliary product. -/
def originalArbitraryFrontierOutside
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth)
    (ρ ext : QState ambient) : QState ambient := fun x =>
  (∏ s ∈ cczLiveSources done \ node.childSources, P.originalArbitrarySourceColumn member column s x) *
    ((future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j x)).prod *
      (ρ x * ext x))

/-- At the next actual bottom-up cut, all past and future data remain
in the same outside factor and are independent of the current bank
coordinates. The extracted children retain the same chosen physical
addresses regardless of their complex columns. -/
theorem originalArbitraryFrontier_cut
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ ext : QState ambient) (hρ : P.TreeResidueSupported member done ρ)
    (hExt : P.TreeExternal member ext) :
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ ext
    SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out ∧
    ∀ x : Qubits ambient,
      P.originalArbitraryFrontier member gates reports hDigits hSlots column done (node :: future) ρ ext x =
        ((∏ i : Fin 14, column (node.childSource i) (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * out x := by
  intro out
  let src := P.originalArbitrarySourceColumn member column
  let left := cczLiveSources done \ node.childSources
  have hOrderPair := List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))
  have hNotNew : Sum.inr node ∉ cczLiveSources done := by
    intro h
    exact (hOrderPair.2.2 node (mem_cczLiveSources.mp h).1 node (by simp)).1 rfl
  refine ⟨?_,?_⟩
  · intro x y h
    have ha : P.OutsideNodeAgree member node x y :=
      fun j hj => h j (fun hw => hj (P.fullBankPlace_subset_honestNodeWires node member hw))
    have hKeep : (∏ s ∈ left, src s x) = ∏ s ∈ left, src s y := by
      apply Finset.prod_congr rfl
      intro s hs
      have hs' := Finset.mem_sdiff.mp hs
      unfold src originalArbitrarySourceColumn
      apply congrArg (column s)
      funext r p
      unfold decoderPacketReport
      apply congrArg packetBit
      apply ha
      rintro ⟨a,j,hp,he⟩
      have hEq := congrArg Prod.fst (P.place.injective he)
      change a = s.packet member r at hEq
      exact CCZTreeNode.magicSource_off_node member (fun h => hNotNew (h ▸ hs'.1)) hs'.2 r (hEq ▸ hp)
    have hFuture : (future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j x)).prod =
        (future.map (fun n => ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j y)).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro n hn
      have hLate := (List.pairwise_cons.mp hOrderPair.2.1).1 n hn
      apply Finset.prod_congr rfl
      intro j _
      apply P.originalAuxRootColumn_owned gates reports hDigits hSlots n j
      intro a j
      apply ha
      rintro ⟨p,k,hp,he⟩
      have hEq := congrArg Prod.fst (P.place.injective he)
      change p = .inr (n,a) at hEq
      exact CCZTreeNode.later_owned_not_mem member hLate.1 hLate.2 a (hEq ▸ hp)
    have hPast := (List.pairwise_append.mp
      (hOrder ▸ CCZTreeNode.cczTreeNodeOrder_retired_disjoint member)).2.2
    have hResidue : ρ x = ρ y := by
      apply hρ
      intro n hn packet j hp
      exact ha _ (P.place_retired_outside_later member (hPast n hn node (by simp)) hp j)
    change (∏ s ∈ left, src s x) * (_ * (ρ x * ext x)) =
      (∏ s ∈ left, src s y) * (_ * (ρ y * ext y))
    rw [hKeep,hFuture,hResidue,hExt node x y ha]
  · intro x
    have hSplit : (∏ s ∈ cczLiveSources done, src s x) =
      (∏ s ∈ left, src s x) * ∏ s ∈ node.childSources, src s x :=
      (Finset.prod_sdiff (cczLiveSources_contains_children hOrder)).symm
    have hChild : (∏ s ∈ node.childSources, src s x) =
        ∏ i : Fin 14, column (node.childSource i) (fun r => P.decoderPacketReport x (node.childPacket member i r)) := by
      rw [CCZTreeNode.childSources,Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      change column (node.childSource i) (fun r => P.decoderPacketReport x ((node.childSource i).packet member r)) = _
      apply congrArg (column (node.childSource i))
      funext r
      exact congrArg (P.decoderPacketReport x) (node.childSource_packet member i r)
    unfold originalArbitraryFrontier
    change (∏ s ∈ cczLiveSources done, src s x) * _ = _
    rw [hSplit,hChild]
    simp only [List.map_cons,List.prod_cons,out,originalArbitraryFrontierOutside]
    ac_rfl

/-- Supply the actual arbitrary encoder input directly from the
remaining chronological original frontier. The packet-wise equality
is the decoder or graph factor at the same live parent addresses. -/
theorem originalArbitraryFrontier_cipher
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ ext : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member ext)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2)
      (P.auxNodeOriginalOrder gates reports hDigits hSlots node i)) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ ext
    let η := P.originalNodeChildrenClearInput node member clear out
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i a, column (node.childSource i) a = originalPaddedChildColumn π (child i) (clear i) a) →
    P.originalArbitraryFrontier member gates reports hDigits hSlots column done (node :: future) ρ ext =
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ := by
  intro K π order out η ξ hChild
  obtain ⟨hOut,hCut⟩ := P.originalArbitraryFrontier_cut member gates reports hDigits hSlots column hOrder ρ ext hρ hExt
  funext x
  have hCipher := P.originalNodeChildrenCipherColumn_eq node member gates reports hDigits hSlots
    split tr b child clear out hOut hMember x
  exact (hCut x).trans (by simpa only [hChild] using hCipher.symm)

/-- Replace exactly the consumed children by the retained parent
on its actual original packet addresses. The past residue acquires
only the current node's retired physical coordinates. -/
theorem originalArbitraryFrontier_advance
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (parent : RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ retire ext : QState ambient) (hρ : P.TreeResidueSupported member done ρ)
    (hRetire : ∀ x y, P.RetiredAgree node member x y → retire x = retire y) :
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ ext
    let next := Function.update column (.inr node) parent
    let ρ' : QState ambient := fun x => retire x * ρ x
    P.TreeResidueSupported member (done ++ [node]) ρ' ∧
    ∀ x : Qubits ambient,
      P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ' ext x =
        parent (fun r => P.decoderPacketReport x (node.retainedPacket member r)) * (retire x * out x) := by
  intro out next ρ'
  refine ⟨?_,?_⟩
  · intro x y h
    exact congrArg₂ (· * ·) (hRetire x y (h node (by simp)))
      (hρ x y (fun n hn => h n (List.mem_append_left _ hn)))
  · intro x
    let left := cczLiveSources done \ node.childSources
    have hNotNew : Sum.inr node ∉ cczLiveSources done := by
      intro h
      have hOrderPair := List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))
      exact (hOrderPair.2.2 node (mem_cczLiveSources.mp h).1 node (by simp)).1 rfl
    have hLeft : (∏ s ∈ left, P.originalArbitrarySourceColumn member next s x) =
        ∏ s ∈ left, P.originalArbitrarySourceColumn member column s x := by
      apply Finset.prod_congr rfl
      intro s hs
      have hNe : s ≠ Sum.inr node := fun h => hNotNew (h ▸ (Finset.mem_sdiff.mp hs).1)
      simp only [originalArbitrarySourceColumn,next,Function.update_of_ne hNe]
    have hParent : P.originalArbitrarySourceColumn member next (.inr node) x =
        parent (fun r => P.decoderPacketReport x (node.retainedPacket member r)) := by
      unfold originalArbitrarySourceColumn next
      rw [Function.update_self]
      rfl
    unfold originalArbitraryFrontier
    rw [cczLiveSources_next hOrder,Finset.prod_insert (fun h => hNotNew (Finset.mem_sdiff.mp h).1),hParent,hLeft]
    unfold ρ' out originalArbitraryFrontierOutside
    ac_rfl

/-- Once all original nodes are processed, the only live column is
the actual retained root. The complete measured residue and the same
outside amplitude occupy the remaining factor. -/
theorem originalArbitraryFrontier_root
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (hDepth : 0 < depth)
    (ρ ext : QState ambient) (x : Qubits ambient) :
    P.originalArbitraryFrontier member gates reports hDigits hSlots column (cczTreeNodeOrder depth) [] ρ ext x =
      column (.inr (cczTreeRoot hDepth))
        (fun r => P.decoderPacketReport x ((cczTreeRoot hDepth).retainedPacket member r)) * (ρ x * ext x) := by
  unfold originalArbitraryFrontier
  rw [cczLiveSources_root hDepth,Finset.prod_singleton,List.map_nil,List.prod_nil,one_mul]
  rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


