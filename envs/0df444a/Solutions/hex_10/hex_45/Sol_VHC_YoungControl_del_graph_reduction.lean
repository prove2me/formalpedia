-- Prove2me | solution 1 for VHC.YoungControl.del_graph_reduction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:16:01.655396+00:00
-- url     : https://prove2.me/submissions/8896628b-c5ab-415d-80e4-4cb7d97d8209
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_26.hex_f5.Thm_VHC_YoungControl_graphElection_correct
import Theorems.hex_3a.hex_7d.Thm_VHC_YoungControl_del_election_encoding_polytime
open VHC VHC.YoungControl

private class UniqueCode (α : Type) [Code α] : Prop where
  cancel (a b : α) (u v : List Sym) :
    Code.code a ++ u = Code.code b ++ v → a = b ∧ u = v

private instance : UniqueCode ℕ where
  cancel a := by
    induction a with
    | zero =>
      intro b u v
      cases b with
      | zero => simp [Code.code]
      | succ b => simp [Code.code, List.replicate_succ]
    | succ a ih =>
      intro b u v
      cases b with
      | zero => simp [Code.code, List.replicate_succ]
      | succ b =>
        intro h
        have hc : Code.code a ++ u = Code.code b ++ v := (List.cons.inj h).2
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hc
        exact ⟨rfl, rfl⟩

private instance {α : Type} [Code α] [UniqueCode α] : UniqueCode (List α) where
  cancel a := by
    induction a with
    | nil =>
      intro b u v; cases b <;> simp [Code.code]
    | cons a l ih =>
      intro b u v
      cases b with
      | nil => simp [Code.code]
      | cons b r =>
        intro h
        have hc : Code.code a ++ (Code.code l ++ u) = Code.code b ++ (Code.code r ++ v) := by
          simpa [Code.code, List.append_assoc, List.flatMap_def] using (List.cons.inj h).2
        obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ hc
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hr
        exact ⟨rfl, rfl⟩

private instance {α β : Type} [Code α] [Code β] [UniqueCode α] [UniqueCode β] :
    UniqueCode (α × β) where
  cancel := by
    rintro ⟨a,b⟩ ⟨c,d⟩ u v h
    change (Code.code a ++ Code.code b) ++ u = (Code.code c ++ Code.code d) ++ v at h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := UniqueCode.cancel _ _ _ _ hr
    exact ⟨rfl, rfl⟩

private theorem code_inj {α : Type} [Code α] [UniqueCode α] {u v : α}
    (h : Code.code u = Code.code v) : u = v :=
  (UniqueCode.cancel u v [] [] (by simpa using h)).1

theorem solution : CookPvsNP.PolyReducible (langOf ISMemberDelete) (langOf (CCDV YoungWinner)) := by
  obtain ⟨f,hf,hmap,hbad⟩ := VHC.YoungControl.del_election_encoding_polytime
  refine ⟨f,hf,fun w => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨graphDelElection x,(graphElection_correct.2 x).mp hx,hmap x⟩
  · rintro ⟨y,hy,he⟩
    by_cases hw : ∃ x : GraphDelInput, w = Code.code x
    · obtain ⟨x,rfl⟩ := hw
      rw [hmap] at he
      obtain rfl := code_inj he
      exact ⟨x,(graphElection_correct.2 x).mpr hy,rfl⟩
    · rw [hbad _ hw] at he
      rcases y with ⟨C,R,k,p⟩
      have hh := congrArg List.length he
      simp [Code.code] at hh
