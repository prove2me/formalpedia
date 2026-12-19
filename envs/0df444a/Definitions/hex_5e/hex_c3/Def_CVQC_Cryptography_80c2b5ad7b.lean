-- Prove2me | Definitions.hex_5e.hex_c3.Def_CVQC_Cryptography_80c2b5ad7b
-- name    : CVQC_Cryptography_80c2b5ad7b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:36:08.649894+00:00
-- url     : https://prove2.me/theorems/5ec3e0aa-b17d-5357-9dff-160c49022edd
-- title:
--   Four Original Key Tape
-- statement:
--   - **Four Original Key Tape.** The pad table retains the original addresses of every live physical word at a prefix of the original Four schedule.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalKeyTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalKeyTape.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalKeyTape.lean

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

import Definitions.hex_4f.hex_d5.Def_CVQC_QuantumCircuits_d8448479f7



set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open scoped Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

/-- The pad table retains the original addresses of every live physical
word at a prefix of the original Four schedule. -/
abbrev FourOriginalTreeKeys (depth n k : ℕ) :=
  FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take k) → Key n

private noncomputable def fourOriginalKeyChildren {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    (FourOriginalLiveLeaf before → Key n) ≃ ((Fin 4 → Key n) × (FourOriginalUntouched before node → Key n)) :=
  (Equiv.arrowCongr (fourOriginalBeforeSplit hOrder) (Equiv.refl (Key n))).trans
    (Equiv.sumArrowEquivProdArrow (Fin 4) (FourOriginalUntouched before node) (Key n))

private noncomputable def fourOriginalKeySurvivor {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    (FourOriginalLiveLeaf (before ++ [node]) → Key n) ≃ (Key n × (FourOriginalUntouched before node → Key n)) :=
  (Equiv.arrowCongr (fourOriginalAfterSplit hOrder).symm (Equiv.refl (Key n))).trans
    ((Equiv.sumArrowEquivProdArrow Unit (FourOriginalUntouched before node) (Key n)).trans
      ((Equiv.funUnique Unit (Key n)).prodCongr (Equiv.refl _)))

private def regroupFourPads {L P R : Type*} : (L × P) × R ≃ (L × R) × P :=
  (Equiv.prodAssoc _ _ _).trans (((Equiv.refl L).prodCongr (Equiv.prodComm P R)).trans
    (Equiv.prodAssoc _ _ _).symm)

/-- The actual Four node's key update is a bijection with a fresh measured
pad, the original first-word key, and all untouched original pads. -/
noncomputable def fourOriginalKeyCut {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (pattern : Fin n → Bool) :
    (FourOriginalLiveLeaf before → Key n) ≃ (FourOriginalLiveLeaf (before ++ [node]) → Key n) × Key (3*n) :=
  (fourOriginalKeyChildren hOrder).trans
    (((distillationMixedKeySplit pattern).prodCongr (Equiv.refl _)).trans
      (regroupFourPads.trans ((fourOriginalKeySurvivor hOrder).symm.prodCongr (Equiv.refl _))))

/-- The measured pad component of the reindexed table is exactly the
actual mixed measurement key of the four ordered child words. -/
theorem fourOriginalKeyCut_consumed {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (pattern : Fin n → Bool)
    (p : FourOriginalLiveLeaf before → Key n) :
    (fourOriginalKeyCut hOrder pattern p).2 =
      (distillationMixedKeySplit pattern (fun j => p (fourOriginalNodeLiveEmbedding hOrder j))).2 := rfl

/-- The new live table places the propagated key on the original first
child and retains every untouched original pad. -/
theorem fourOriginalKeyCut_live {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (pattern : Fin n → Bool)
    (p : FourOriginalLiveLeaf before → Key n) :
    fourOriginalKeySurvivor hOrder (fourOriginalKeyCut hOrder pattern p).1 =
      ((distillationMixedKeySplit pattern (fun j => p (fourOriginalNodeLiveEmbedding hOrder j))).1,fun l => p l.val) :=
  (fourOriginalKeySurvivor hOrder).apply_symm_apply _

/-- The retained key is the verifier's replayed Clifford sum whenever the
incoming live table supplies its replayed child keys. -/
theorem fourOriginalKeyCut_replayed {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (pattern : Fin n → Bool)
    (p : FourOriginalLiveLeaf before → Key n) (leaves : ℕ → Key n)
    (hChild : ∀ j, p (fourOriginalNodeLiveEmbedding hOrder j) = node.replayedKeys pattern leaves j) :
    let split := fourOriginalKeyCut hOrder pattern p
    split.2 = (distillationMixedKeySplit pattern (node.replayedKeys pattern leaves)).2 ∧
      (fourOriginalKeySurvivor hOrder split.1).1 =
        distillationReplayKey pattern leaves (node.childLeaf 0).val (node.1.val+1) := by
  intro split
  have h := funext hChild
  rw [show split.2 = _ from fourOriginalKeyCut_consumed hOrder pattern p, h]
  refine ⟨rfl,?_⟩
  rw [show fourOriginalKeySurvivor hOrder split.1 = _ from fourOriginalKeyCut_live hOrder pattern p,h]
  exact node.updateColumns_liveKey pattern leaves

noncomputable def fourOriginalKeyAtCut {depth n : ℕ} (pattern : Fin n → Bool) (k : ℕ)
    (hk : k < (fourTreeNodeOrder depth).length) :
    FourOriginalTreeKeys depth n k ≃ FourOriginalTreeKeys depth n (k+1) × Key (3*n) :=
  (fourOriginalKeyCut (fourOriginalTree_prefix hk) pattern).trans
    ((Equiv.arrowCongr (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l)
      (List.take_succ_eq_append_getElem hk).symm)) (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem fourOriginalKeyCut_at {depth n : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (pattern : Fin n → Bool)
    (p : FourOriginalLiveLeaf before → Key n) (l : FourOriginalLiveLeaf (before ++ [node])) :
    (fourOriginalKeyCut hOrder pattern p).1 l =
      if node.childLeaf 0 = l.val then
        (distillationMixedKeySplit pattern (fun j => p (fourOriginalNodeLiveEmbedding hOrder j))).1
      else p ((fourOriginalLiveLeaf_after before node l).val) := by
  let E := fourOriginalAfterSplit hOrder
  let u := (fourOriginalKeyCut hOrder pattern p).1
  have h := fourOriginalKeyCut_live hOrder pattern p
  by_cases hLeaf : node.childLeaf 0 = l.val
  · have hAt : E (.inl ()) = l := Subtype.ext hLeaf
    rw [if_pos hLeaf,← hAt]
    exact congrArg Prod.fst h
  · have hAway : l.val ∉ Set.range node.childLeaf := by
      rintro ⟨j,hj⟩
      refine Fin.cases (motive := fun j => node.childLeaf j = l.val → False) hLeaf (fun j' hj' => ?_) j hj
      exact l.property node (List.mem_append_right _ List.mem_cons_self) j' hj'
    let a : FourOriginalUntouched before node := ⟨(fourOriginalLiveLeaf_after before node l).val,hAway⟩
    have hAt : E (.inr a) = l := Subtype.ext rfl
    rw [if_neg hLeaf,← hAt]
    exact congrFun (congrArg Prod.snd h) a

/-- Height of the most recent completed subtree on an original first leaf. -/
def fourOriginalLeafHeight {depth : ℕ} (nodes : List (FourTreeNode depth)) (l : Fin (4^depth)) : ℕ :=
  nodes.foldl (fun h a => if a.childLeaf 0 = l then a.1.val+1 else h) 0

private theorem fourOriginalLeafHeight_ignore {depth : ℕ} (nodes : List (FourTreeNode depth)) (l : Fin (4^depth))
    (hAway : ∀ a ∈ nodes, a.childLeaf 0 ≠ l) (h : ℕ) :
    nodes.foldl (fun h a => if a.childLeaf 0 = l then a.1.val+1 else h) h = h := by
  induction nodes with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons,if_neg (hAway a List.mem_cons_self)]
    exact ih (fun b hb => hAway b (List.mem_cons_of_mem _ hb))

/-- Each active child already contains its complete lower subtree. -/
theorem fourOriginalLeafHeight_child {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (j : Fin 4) :
    fourOriginalLeafHeight before (node.childLeaf j) = node.1.val := by
  by_cases level : 0 < node.1.val
  · obtain ⟨earlier,between,prior,hBefore,hHeight,hLeaf,hBetween⟩ := fourTreeChild_previous hOrder j level
    unfold fourOriginalLeafHeight
    rw [hBefore,List.foldl_append,List.foldl_cons,if_pos hLeaf,hHeight]
    exact fourOriginalLeafHeight_ignore between (node.childLeaf j)
      (fun a ha hEq => hBetween a ha ⟨0,hEq⟩) _
  · have hLevel : node.1.val = 0 := Nat.eq_zero_of_not_pos level
    rw [hLevel]
    apply fourOriginalLeafHeight_ignore
    intro a ha hLeaf
    have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
    have h := hPair.2.2 a ha node List.mem_cons_self
    have hEq : a.1 = node.1 := by
      apply Fin.ext
      have hl : a.1.val ≤ node.1.val := h.2
      omega
    exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level hEq h.1) ⟨0,hLeaf⟩ ⟨j,rfl⟩

/-- The complete independent pad tape can be peeled in the literal original
order, preserving the unrevealed live keys at each prefix. -/
noncomputable def fourOriginalKeyTape {depth n : ℕ} (pattern : Fin n → Bool) :
    (k : ℕ) → k ≤ (fourTreeNodeOrder depth).length →
      FourOriginalTreeKeys depth n 0 ≃ FourOriginalTreeKeys depth n k × (Fin k → Key (3*n))
  | 0, _ =>
    { toFun := fun p => (p,Fin.elim0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
  | k+1, h => (fourOriginalKeyTape pattern k (Nat.le_of_lt (Nat.lt_of_succ_le h))).trans
      (((fourOriginalKeyAtCut pattern k (Nat.lt_of_succ_le h)).prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Fin.snocEquiv (fun _ => Key (3*n))))))

private theorem fourOriginalLiveLeaf_cast_val {depth : ℕ} {before after : List (FourTreeNode depth)}
    (h : before = after) (l : FourOriginalLiveLeaf before) :
    (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l) h) l).val = l.val := by
  subst after
  rfl

private theorem fourOriginalKeyTape_live_replay {depth n : ℕ} (pattern : Fin n → Bool)
    (p : FourOriginalTreeKeys depth n 0) (leaves : ℕ → Key n)
    (hLeaves : ∀ l, p l = leaves l.val.val) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder depth).length)
    (l : FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take k)) :
    (fourOriginalKeyTape pattern k hk p).1 l =
      distillationReplayKey pattern leaves l.val.val (fourOriginalLeafHeight ((fourTreeNodeOrder depth).take k) l.val) := by
  induction k with
  | zero =>
    change p l = distillationReplayKey pattern leaves l.val.val 0
    rw [distillationReplayKey_leaf,hLeaves]
  | succ k ih =>
    let h := Nat.lt_of_succ_le hk
    let node := (fourTreeNodeOrder depth)[k]'h
    let before := (fourTreeNodeOrder depth).take k
    let after := (fourTreeNodeOrder depth).drop (k+1)
    let hOrder : fourTreeNodeOrder depth = before ++ node::after := fourOriginalTree_prefix h
    let tab := (fourOriginalKeyTape pattern k h.le p).1
    let hList : (fourTreeNodeOrder depth).take (k+1) = before ++ [node] := List.take_succ_eq_append_getElem h
    let l' : FourOriginalLiveLeaf (before ++ [node]) := Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) hList) l
    have hLeaf : l'.val = l.val := fourOriginalLiveLeaf_cast_val hList l
    have hChild (j : Fin 4) : tab (fourOriginalNodeLiveEmbedding hOrder j) = node.replayedKeys pattern leaves j := by
      have he := ih h.le (fourOriginalNodeLiveEmbedding hOrder j)
      change tab (fourOriginalNodeLiveEmbedding hOrder j) = distillationReplayKey pattern leaves (node.childLeaf j).val
        (fourOriginalLeafHeight before (node.childLeaf j)) at he
      rw [fourOriginalLeafHeight_child hOrder j] at he
      exact he
    change (fourOriginalKeyCut hOrder pattern tab).1 l' = _
    rw [fourOriginalKeyCut_at hOrder pattern tab l',← hLeaf,hList,fourOriginalLeafHeight,List.foldl_append,List.foldl_cons,
      List.foldl_nil]
    by_cases hl : node.childLeaf 0 = l'.val
    · rw [if_pos hl,if_pos hl,← hl,show (fun j => tab (fourOriginalNodeLiveEmbedding hOrder j)) = _ from funext hChild]
      exact node.updateColumns_liveKey pattern leaves
    · rw [if_neg hl,if_neg hl]
      exact ih h.le (fourOriginalLiveLeaf_after before node l').val

/-- The chronological independent consumed tape agrees with the pad
used by the literal original replay at the same node. -/
theorem fourOriginalKeyTape_consumedAt {depth n : ℕ} (pattern : Fin n → Bool)
    (p : FourOriginalTreeKeys depth n 0) (leaves : ℕ → Key n)
    (hLeaves : ∀ l, p l = leaves l.val.val) (k : ℕ) (hk : k < (fourTreeNodeOrder depth).length) :
    (fourOriginalKeyTape pattern (k+1) (Nat.succ_le_of_lt hk) p).2 (Fin.last k) =
      (distillationMixedKeySplit pattern (((fourTreeNodeOrder depth)[k]).replayedKeys pattern leaves)).2 := by
  let hOrder := fourOriginalTree_prefix hk
  let tab := (fourOriginalKeyTape pattern k hk.le p).1
  change Fin.snoc (α := fun _ => Key (3*n)) (fourOriginalKeyTape pattern k hk.le p).2
    (fourOriginalKeyCut hOrder pattern tab).2 (Fin.last k) = _
  rw [Fin.snoc_last,fourOriginalKeyCut_consumed]
  congr 2
  funext j
  have he := fourOriginalKeyTape_live_replay pattern p leaves hLeaves k hk.le (fourOriginalNodeLiveEmbedding hOrder j)
  change tab (fourOriginalNodeLiveEmbedding hOrder j) = distillationReplayKey pattern leaves
    (((fourTreeNodeOrder depth)[k]).childLeaf j).val
    (fourOriginalLeafHeight ((fourTreeNodeOrder depth).take k) (((fourTreeNodeOrder depth)[k]).childLeaf j)) at he
  rw [fourOriginalLeafHeight_child hOrder j] at he
  exact he

theorem fourOriginalKeyTape_spent {depth n : ℕ} (pattern : Fin n → Bool)
    (p : FourOriginalTreeKeys depth n 0) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder depth).length)
    (i : Fin k) :
    (fourOriginalKeyTape pattern k hk p).2 i =
      (fourOriginalKeyTape pattern (i.val+1) (i.isLt.trans_le hk) p).2 (Fin.last i.val) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases (motive := fun i => (fourOriginalKeyTape pattern (k+1) hk p).2 i =
      (fourOriginalKeyTape pattern (i.val+1) (i.isLt.trans_le hk) p).2 (Fin.last i.val)) rfl (fun j => ?_) i
    let h := Nat.lt_of_succ_le hk
    change Fin.snoc (α := fun _ => Key (3*n)) (fourOriginalKeyTape pattern k h.le p).2
      (fourOriginalKeyAtCut pattern k h (fourOriginalKeyTape pattern k h.le p).1).2 j.castSucc = _
    rw [Fin.snoc_castSucc]
    exact ih h.le j

/-- On the full original tree, the remaining private key is one
independent uniform root pad alongside the chronological consumed tape. -/
noncomputable def fourOriginalFullKeyTape {depth n : ℕ} (pattern : Fin n → Bool) :
    (Fin (4^depth) → Key n) ≃ Key n × (Fin (fourTreeNodeOrder depth).length → Key (3*n)) :=
  let order := fourTreeNodeOrder depth
  let start : Fin (4^depth) ≃ FourOriginalLiveLeaf (order.take 0) :=
    { toFun := fun l => ⟨l,fun _ h => by cases h⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let finish : FourOriginalLiveLeaf (order.take order.length) ≃ Unit :=
    (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l) (List.take_length (l := order)))).trans
      (fourOriginalLiveLeaf_done depth)
  let output := (Equiv.arrowCongr finish (Equiv.refl (Key n))).trans (Equiv.funUnique Unit (Key n))
  (Equiv.arrowCongr start (Equiv.refl _)).trans
    ((fourOriginalKeyTape pattern order.length le_rfl).trans (output.prodCongr (Equiv.refl _)))

/-- The independent coordinates of the full chronological tape coincide
with the original strict controller's consumed pad at every physical node. -/
theorem fourOriginalFullKeyTape_consumed {depth n : ℕ} (pattern : Fin n → Bool)
    (p : Fin (4^depth) → Key n) (leaves : ℕ → Key n)
    (hLeaves : ∀ j, p j = leaves j.val) (i : Fin (fourTreeNodeOrder depth).length) :
    (fourOriginalFullKeyTape pattern p).2 i =
      (distillationMixedKeySplit pattern (((fourTreeNodeOrder depth)[i]).replayedKeys pattern leaves)).2 := by
  let p' : FourOriginalTreeKeys depth n 0 := fun j => p j.val
  change (fourOriginalKeyTape pattern _ le_rfl p').2 i = _
  rw [fourOriginalKeyTape_spent pattern p' _ le_rfl i]
  exact fourOriginalKeyTape_consumedAt pattern p' leaves (fun j => hLeaves j.val) i.val i.isLt

/-- The local cut peels the same pad as the complete key table at that
clock and leaves precisely the next live table. -/
theorem fourOriginalKeyTape_cut {depth n : ℕ} (pattern : Fin n → Bool)
    (p : Fin (4^depth) → Key n) (i : Fin (fourTreeNodeOrder depth).length) :
    let p' : FourOriginalTreeKeys depth n 0 := fun j => p j.val
    fourOriginalKeyAtCut pattern i.val i.isLt (fourOriginalKeyTape pattern i.val i.isLt.le p').1 =
      ((fourOriginalKeyTape pattern (i.val+1) i.isLt p').1,(fourOriginalFullKeyTape pattern p).2 i) := by
  intro p'
  apply Prod.ext
  · rfl
  · change _ = (fourOriginalKeyTape pattern (fourTreeNodeOrder depth).length le_rfl p').2 i
    rw [fourOriginalKeyTape_spent]
    change _ = Fin.snoc (α := fun _ => Key (3*n)) (fourOriginalKeyTape pattern i.val i.isLt.le p').2
      (fourOriginalKeyAtCut pattern i.val i.isLt (fourOriginalKeyTape pattern i.val i.isLt.le p').1).2
      (Fin.last i.val)
    rw [Fin.snoc_last]

/-- All entries of the completed live table are the unique kept root
entry, including the one-leaf depth-zero tree. -/
theorem fourOriginalKeyTape_terminal {depth n : ℕ} (pattern : Fin n → Bool)
    (p : Fin (4^depth) → Key n) (l : FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take (fourTreeNodeOrder depth).length)) :
    let p' : FourOriginalTreeKeys depth n 0 := fun j => p j.val
    (fourOriginalKeyTape pattern (fourTreeNodeOrder depth).length le_rfl p').1 l = (fourOriginalFullKeyTape pattern p).1 := by
  intro p'
  let order := fourTreeNodeOrder depth
  let E : FourOriginalLiveLeaf (order.take order.length) ≃ Unit :=
    (Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) (List.take_length (l := order)))).trans
      (fourOriginalLiveLeaf_done depth)
  change (fourOriginalKeyTape pattern order.length le_rfl p').1 l =
    (fourOriginalKeyTape pattern order.length le_rfl p').1 (E.symm ())
  exact congrArg (fourOriginalKeyTape pattern order.length le_rfl p').1 (E.injective (Subsingleton.elim _ _))

/-- The completed first leaf has the full tree height. -/
theorem fourOriginalLeafHeight_root (depth : ℕ) :
    fourOriginalLeafHeight (fourTreeNodeOrder depth) (0 : Fin (4^depth)) = depth := by
  cases depth with
  | zero => rfl
  | succ d =>
    let h := (Fin.last d)
    have hOne : 4^((d+1)-(h.val+1)) = 1 := by simp [h]
    let root : FourTreeNode (d+1) := ⟨h,Fin.cast hOne.symm 0⟩
    have hLast : (List.finRange (4^((d+1)-(h.val+1)))).map (fun i => (⟨h,i⟩ : FourTreeNode (d+1))) = [root] := by
      apply List.ext_getElem
      · simp [h]
      · intro i hi hI
        have hZero : i = 0 := by simpa using Nat.lt_one_iff.mp (show i < 1 from hI)
        subst i
        rw [List.getElem_map,List.getElem_finRange]
        change (⟨h,_⟩ : FourTreeNode (d+1)) = root
        exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    have hRoot : root.childLeaf 0 = 0 := by
      apply Fin.ext
      change root.2.val*4^(root.1.val+1)+0*4^root.1.val = 0
      simp [root]
    unfold fourOriginalLeafHeight fourTreeNodeOrder
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_singleton]
    change (List.foldl _ 0 (_ ++ (List.finRange (4^((d+1)-(h.val+1)))).map
      (fun i => (⟨h,i⟩ : FourTreeNode (d+1))))) = _
    rw [hLast,List.foldl_append,List.foldl_cons,List.foldl_nil,if_pos hRoot]
    rfl

/-- The last independent original key is exactly the controller's
propagated physical pad on the first selected leaf. -/
theorem fourOriginalFullKeyTape_root {depth n : ℕ} (pattern : Fin n → Bool)
    (p : Fin (4^depth) → Key n) (leaves : ℕ → Key n)
    (hLeaves : ∀ j, p j = leaves j.val) :
    (fourOriginalFullKeyTape pattern p).1 = distillationReplayKey pattern leaves 0 depth := by
  let order := fourTreeNodeOrder depth
  let p' : FourOriginalTreeKeys depth n 0 := fun j => p j.val
  let h := List.take_length (l := order)
  let base := (fourOriginalLiveLeaf_done depth).symm ()
  let l : FourOriginalLiveLeaf (order.take order.length) := (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l) h.symm)) base
  have hLeaf : l.val = 0 := fourOriginalLiveLeaf_cast_val h.symm base
  change (fourOriginalKeyTape pattern order.length le_rfl p').1 l = _
  rw [fourOriginalKeyTape_live_replay pattern p' leaves (fun j => hLeaves j.val),hLeaf]
  have hHeight : fourOriginalLeafHeight (order.take order.length) (0 : Fin (4^depth)) = depth :=
    h.symm ▸ fourOriginalLeafHeight_root depth
  rw [hHeight]
  rfl

end QSampVerif.Distillation


