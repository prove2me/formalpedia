-- Prove2me | Definitions.hex_a2.hex_69.Def_SscFamilyStream
-- name    : SscFamilyStream
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:33.621813+00:00
-- url     : https://prove2.me/theorems/a2698c6c-981b-567b-be82-1b1c4eb370dc
-- title:
--   Enumeration of all small members
-- statement:
--   A finite ordered enumeration visits every small member once.

import Definitions.hex_5b.hex_8f.Def_SscFamilyCursor

namespace Ssc.FamilyCursor

open Colex

def above {m : ℕ} (F : Family m) (S : Finset (Fin m)) := F.filter (fun T=>toColex S<toColex T)

theorem noLater {m : ℕ} (F : Family m) (down : Downward F) (S : Finset (Fin m))
    (done_ : next F S=none) : above F S=∅ := by
  have all_ := nextSpec F down S
  rw [done_] at all_
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T mem
  obtain ⟨inF,lt⟩ := Finset.mem_filter.mp mem
  exact (not_lt_of_ge (all_ T inF)) lt

theorem smallerTail {m : ℕ} (F : Family m) (down : Downward F) (S R : Finset (Fin m)) (hit : next F S=some R) :
    R∈above F S ∧ above F R=(above F S).erase R := by
  have sound := nextSpec F down S
  rw [hit] at sound
  obtain ⟨ok,adv,least⟩ := sound
  refine ⟨Finset.mem_filter.mpr ⟨ok,adv⟩,?_⟩
  ext T
  simp only [above,Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨valid,above'⟩
    exact ⟨fun eq=>above'.ne (congrArg toColex eq.symm), valid,adv.trans above'⟩
  · rintro ⟨ne,valid,later⟩
    exact ⟨valid,lt_of_le_of_ne (least T valid later)
      (fun eq=>ne (congrArg ofColex eq).symm)⟩

/-- The output list is a mathematical specification. The iterator stores only the current subset. -/
def tailStream {m : ℕ} (F : Family m) : ℕ→Finset (Fin m)→List (Finset (Fin m))
  | 0,_ => []
  | n+1,S => match next F S with
    | none => []
    | some R => R::tailStream F n R

theorem tailSpec {m : ℕ} (F : Family m) (down : Downward F) (n : ℕ) (S : Finset (Fin m))
    (size : (above F S).card=n) :
    (tailStream F n S).toFinset=above F S ∧ (tailStream F n S).Nodup ∧
      (tailStream F n S).length=n := by
  induction n generalizing S with
  | zero =>
    have empty := Finset.card_eq_zero.mp size
    simp [tailStream,empty]
  | succ n ih =>
    cases go : next F S with
    | none => rw [noLater F down S go,Finset.card_empty] at size; omega
    | some R =>
      obtain ⟨mem,equal⟩ := smallerTail F down S R go
      have smaller : (above F R).card=n := by rw [equal,Finset.card_erase_of_mem mem,size]; omega
      obtain ⟨set_,unique,len⟩ := ih R smaller
      simp only [tailStream,go,List.toFinset_cons,List.nodup_cons,List.length_cons,set_,len,
        Nat.succ_eq_add_one, and_true]
      refine ⟨by rw [equal,Finset.insert_erase mem],?_,unique⟩
      intro bad
      have inTail : R∈(tailStream F n R).toFinset := List.mem_toFinset.mpr bad
      rw [set_,equal] at inTail
      exact Finset.notMem_erase R _ inTail

def stream {m : ℕ} (F : Family m) :=
  if (∅ : Finset (Fin m))∈F then ∅::tailStream F (above F ∅).card ∅ else []

theorem allMembers {m : ℕ} (F : Family m) (down : Downward F) :
    (stream F).toFinset=F ∧ (stream F).Nodup ∧ (stream F).length=F.card := by
  by_cases starts : (∅:Finset (Fin m))∈F
  · have eq : above F ∅=F.erase ∅ := by
      ext T
      simp only [above,Finset.mem_filter,Finset.mem_erase,Finset.Colex.toColex_empty]
      constructor
      · rintro ⟨ht,lt⟩
        exact ⟨fun e=>lt.ne (by simp [e]),ht⟩
      · rintro ⟨ne,ht⟩
        refine ⟨ht,bot_lt_iff_ne_bot.mpr ?_⟩
        intro e
        exact ne (congrArg ofColex e)
    obtain ⟨members,nd,len⟩ := tailSpec F down _ ∅ rfl
    have small := Finset.card_erase_of_mem starts
    have pos := Finset.card_pos.mpr ⟨_,starts⟩
    have excluded : (∅:Finset (Fin m))∉tailStream F (above F ∅).card ∅ := by
      intro h
      have belongs := List.mem_toFinset.mpr h
      rw [members,eq] at belongs
      exact Finset.notMem_erase _ _ belongs
    rw [stream,if_pos starts]
    refine ⟨?_,List.nodup_cons.mpr ⟨excluded,nd⟩,?_⟩
    · rw [List.toFinset_cons,members,eq,Finset.insert_erase starts]
    · rw [List.length_cons,len,eq,small]; omega
  · have empty : F=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun S hs=>starts (down S hs ∅ (Finset.empty_subset _)))
    simp [stream,starts,empty]

theorem smallDown {m : ℕ} (F : Family m) (ell : ℕ) (down : Downward F) : Downward (small F ell) := by
  intro S hs T sub
  obtain ⟨mem,card⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨down _ mem _ sub,(Finset.card_le_card sub).trans card⟩

end Ssc.FamilyCursor


