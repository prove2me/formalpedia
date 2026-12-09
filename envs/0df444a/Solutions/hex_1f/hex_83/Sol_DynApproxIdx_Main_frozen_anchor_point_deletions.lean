-- Prove2me | solution 1 for DynApproxIdx.Main.frozen_anchor_point_deletions
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:43:58.037762+00:00
-- url     : https://prove2.me/submissions/6022ca29-dea1-473a-8138-986fe1c37124

import Definitions.hex_ac.hex_c5.Def_DynApproxIdx_Main_FrozenAnchorPointDeletions
import Theorems.hex_34.hex_97.Thm_DynApproxIdx_Main_frozen_anchor_coordinate_shifts
import Theorems.hex_a4.hex_fb.Thm_DynApproxIdx_Main_frozen_anchor_deletion_directory
import Theorems.hex_58.hex_fa.Thm_DynApproxIdx_Main_indexed_two_sided_edit_nesting
import Theorems.hex_84.hex_e1.Thm_DynApproxIdx_Main_indexed_two_sided_hamming_nesting

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.FrozenAnchorCoordinates
open DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.FrozenAnchorDirectory DynApproxIdx.Main.FrozenAnchorPointDeletions
open DynApproxIdx.Main.FrozenAnchorRectangleQuery DynApproxIdx.Main.TerminalPairs
private theorem ordered_coords (off : ℕ) (gs : List Gap) :
    (∀ x∈observed off gs,off≤x.1) ∧ (observed off gs).Pairwise (fun a b=>a.1≤b.1) := by
  induction gs generalizing off with
  | nil => simp [observed]
  | cons g gs ih =>
    obtain ⟨base,sort⟩:=ih (off+g.delta)
    constructor
    · intro x mem
      change x∈(off+g.delta,g.alive)::observed (off+g.delta) gs at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · simp
      · have :=base _ tail;omega
    · exact List.pairwise_cons.mpr ⟨base,sort⟩

private theorem same_gaps (off : ℕ) (xs : List Gap) : distances off (observed off xs)=xs := by
  induction xs generalizing off with
  | nil=>rfl
  | cons g gs ih=>cases g with | mk a b=>simp [observed,distances,ih]

private theorem erased_one (s : Store) (ok : Sound operations s) (p : ℕ) :
    let t:=erase s p
    Sound operations t.1 ∧ (∀ i∈t.2.1,i∈activeIDs s) ∧
    activeIDs t.1=activeIDs s\{i | i∈t.2.1} := by
  intro t
  obtain ⟨good,_,_,found,contents,_⟩:=frozen_anchor_deletion_directory s ok p
  let old:=observed 0 (flatten s)
  change ∀ i∈t.2.1, old[i]?=some (p,true) ∧ _ at found
  change observed 0 (flatten t.1)=t.2.1.elim old (fun i=>old.set i (p,false)) at contents
  have legal (i : ℕ) (hit : i∈t.2.1) : i∈activeIDs s := by
    change (old.map Prod.snd)[i]?=some true
    rw [List.getElem?_map,(found i hit).1];rfl
  refine ⟨good,legal,?_⟩
  ext i
  change ((observed 0 (flatten t.1)).map Prod.snd)[i]?=some true ↔ (old.map Prod.snd)[i]?=some true ∧ i∉t.2.1
  rw [contents]
  cases h:t.2.1 with
  | none=>simp
  | some id=>
    simp only [Option.elim_some,List.map_set,Option.mem_some_iff]
    by_cases same : id=i
    · subst id
      have before:=(found i h).1
      obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp before
      simp [List.getElem?_set_self (by simpa using bound : i<(old.map Prod.snd).length)]
    · simp [List.getElem?_set_ne same,same]

private theorem retired_chain (s : Store) (ok : Sound operations s) (lost : List ℕ) :
    let t:=retire s lost
    Sound operations t.1 ∧ t.2.1.Nodup ∧ (∀ i∈t.2.1,i∈activeIDs s) ∧
    activeIDs t.1=activeIDs s\{i | i∈t.2.1} := by
  induction lost generalizing s with
  | nil=>simp [retire,ok]
  | cons p ps ih=>
    let x:=erase s p
    let y:=retire x.1 ps
    obtain ⟨good,live,after⟩:=erased_one s ok p
    obtain ⟨gy,uy,ly,ay⟩:=ih x.1 good
    change (∀ i∈x.2.1,i∈activeIDs s) at live
    change activeIDs x.1=activeIDs s\{i | i∈x.2.1} at after
    change (∀ i∈y.2.1,i∈activeIDs x.1) at ly
    change activeIDs y.1=activeIDs x.1\{i|i∈y.2.1} at ay
    rw [after] at ly ay
    change Sound operations y.1 ∧ (x.2.1.toList++y.2.1).Nodup ∧ _
    refine ⟨gy,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨by cases x.2.1 <;> simp,uy,?_⟩
      intro a ha b hb same
      subst b
      exact (ly _ hb).2 (by simpa using ha)
    · intro i mem
      change i∈x.2.1.toList++y.2.1 at mem
      rcases List.mem_append.mp mem with fresh|rest
      · exact live i (by simpa using fresh)
      · exact (ly i rest).1
    · change activeIDs y.1=_
      rw [ay]
      ext i
      change (i∈activeIDs s ∧ i∉x.2.1) ∧ i∉y.2.1 ↔ i∈activeIDs s ∧ i∉x.2.1.toList++y.2.1
      simp only [List.mem_append,Option.mem_toList,not_or,and_assoc];rfl

private theorem advanced (b : Block) (r : Ready b) (lost : List ℕ) (edits : List (Bool×ℕ)) :
    let z:=advance b lost edits
    z.retired.Nodup ∧ (∀ id∈z.retired,id∈activeIDs b.positions) ∧
    activeIDs z.block.positions=activeIDs b.positions\{i|i∈z.retired} := by
  intro z
  let y:=retire b.positions lost
  let xs:=observed 0 (flatten y.1)
  obtain ⟨ok,unique,legal,after⟩:=retired_chain b.positions r.1 lost
  obtain ⟨_,_,layout,_,_,_⟩:=frozen_anchor_coordinate_shifts y.1 ok xs (ordered_coords ..).2 (same_gaps 0 _).symm edits
  have invariant : activeIDs z.block.positions=activeIDs y.1 := by
    have mask : FrozenAnchorBlocks.flags z.block.positions=FrozenAnchorBlocks.flags y.1 := by
      change (observed 0 (flatten (shifts y.1 edits).1)).map Prod.snd=xs.map Prod.snd
      rw [layout,List.map_map];rfl
    ext i;change (FrozenAnchorBlocks.flags z.block.positions)[i]?=some true ↔ (FrozenAnchorBlocks.flags y.1)[i]?=some true
    rw [mask]
  exact ⟨unique,legal,invariant.trans after⟩

private theorem append_valid (S : Set ℕ) (a b : List RROp) :
    RRValidFrom S (a++b) ↔ RRValidFrom S a ∧ RRValidFrom (a.foldl (fun V op=>op.apply V) S) b := by
  induction a generalizing S with
  | nil=>simp [RRValidFrom]
  | cons op a ih=>simp only [List.cons_append,RRValidFrom,List.foldl_cons,ih,and_assoc]

private theorem revoke (pts : List Point) (single : ∀ (S : Set ℕ) (id : ℕ),id∈S →
    RRValidFrom (TerminalPairs.active pts S) ((copyIndices pts id).map RROp.del) ∧
    ((copyIndices pts id).map RROp.del).foldl (fun T op=>op.apply T) (TerminalPairs.active pts S)=TerminalPairs.active pts (S\{id}))
    (S : Set ℕ) (xs : List ℕ) (unique : xs.Nodup) (valid : ∀ id∈xs,id∈S) :
    RRValidFrom (TerminalPairs.active pts S) (mutations pts xs) ∧
    (mutations pts xs).foldl (fun T op=>op.apply T) (TerminalPairs.active pts S)=
      TerminalPairs.active pts (S\{i|i∈xs}) := by
  induction xs generalizing S with
  | nil=>simp [mutations,RRValidFrom]
  | cons i xs ih=>
    obtain ⟨diff,ux⟩:=List.nodup_cons.mp unique
    obtain ⟨first,eq⟩:=single S i (valid i (by simp))
    have rest (q : ℕ) (mem : q∈xs) : q∈S\{i} :=
      ⟨valid q (List.mem_cons_of_mem _ mem),by intro same;exact diff ((Set.mem_singleton_iff.mp same) ▸ mem)⟩
    obtain ⟨later,fresh⟩:=ih (S\{i}) ux rest
    change RRValidFrom _ (((copyIndices pts i).map RROp.del)++mutations pts xs) ∧ _
    refine ⟨(append_valid ..).mpr ⟨first,eq ▸ later⟩,?_⟩
    change (((copyIndices pts i).map RROp.del)++mutations pts xs).foldl _ _=_
    rw [List.foldl_append,eq,fresh]
    congr 1;ext q;simp [and_assoc]

theorem solution (b : Block) (ready : Ready b) (lost : List ℕ) (edits : List (Bool×ℕ))
    (kind : Bool) (texts : ℕ→List ℕ) (m k i : ℕ) :
    let changed:=advance b lost edits
    let plane:=tiles kind texts b m k i
    let updates:=mutations plane changed.retired
    changed.retired.Nodup ∧ (∀ id∈changed.retired,id∈activeIDs b.positions) ∧
    RRValidFrom (TerminalPairs.active plane (activeIDs b.positions)) updates ∧
    updates.foldl (fun T op=>op.apply T) (TerminalPairs.active plane (activeIDs b.positions))=
      TerminalPairs.active plane (activeIDs changed.block.positions) ∧
    updates.length=(changed.retired.map (fun id=>(copyIndices plane id).length)).sum := by
  intro changed plane updates
  obtain ⟨unique,valid,after⟩:=advanced b ready lost edits
  have one (S : Set ℕ) (id : ℕ) (hit : id∈S) :
      RRValidFrom (TerminalPairs.active plane S) ((copyIndices plane id).map RROp.del) ∧
      ((copyIndices plane id).map RROp.del).foldl (fun T op=>op.apply T) (TerminalPairs.active plane S)=TerminalPairs.active plane (S\{id}) := by
    let left:=fun i=>(key texts b i).2.1.reverse
    let right:=fun i=>(key texts b i).2.2
    cases kind
    · exact (indexed_two_sided_hamming_nesting (List.range b.table.size) List.nodup_range S left right m k [] [] (by simp) (by simp)).2.1 i id hit
    · exact (indexed_two_sided_edit_nesting (List.range b.table.size) List.nodup_range S left right m k [] [] (by simp) (by simp)).2.1 i id hit
  obtain ⟨correct,result⟩:=revoke plane one (activeIDs b.positions) changed.retired unique valid
  refine ⟨unique,valid,correct,?_,?_⟩
  · rw [after];exact result
  · simp [updates,mutations,List.length_flatMap]
