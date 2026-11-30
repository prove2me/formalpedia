-- Prove2me | solution 1 for ArrighiStarFree.HalfLevel.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T00:05:40.439731+00:00
-- url     : https://prove2.me/submissions/70e3328b-66b3-464f-9270-66df24f478b1

import Definitions.hex_8a.hex_fb.Def_ArrighiStarFree_HalfLevel_Words
import Mathlib.Data.List.OfFn

namespace ArrighiStarFree.HalfLevel

private theorem shuffle_prepend {α : Type*} {u v w : List α} (h : Shuffle u v w)
    (a b : List α) : Shuffle (a ++ u) (b ++ v) (a ++ b ++ w) := by
  obtain ⟨k, us, vs, rfl, rfl, rfl⟩ := h
  refine ⟨k + 1, Fin.cons a us, Fin.cons b vs, ?_, ?_, ?_⟩
  all_goals simp [List.ofFn_succ, List.append_assoc]

private theorem shuffle_of_sublist {α : Type*} {u w : List α} (h : u.Sublist w) :
    ∃ v, Shuffle u v w := by
  induction h with
  | slnil => exact ⟨[], 0, fun _ => [], fun _ => [], rfl, rfl, rfl⟩
  | cons a h ih =>
      exact ih.elim fun v hv => ⟨a :: v, by simpa using shuffle_prepend hv [] [a]⟩
  | cons_cons a h ih =>
      exact ih.elim fun v hv => ⟨v, by simpa using shuffle_prepend hv [a] []⟩

private theorem extendPieces {α : Type*} {n : ℕ} (xs : Fin (n + 1) → List α)
    {w : List α} (h : (List.ofFn xs).flatten.Sublist w) :
    ∃ ys : Fin (n + 1) → List α, (∀ i, (xs i).Sublist (ys i)) ∧
      w = (List.ofFn ys).flatten := by
  induction n generalizing w with
  | zero =>
      exact ⟨fun _ => w,
        fun i => Fin.cases (motive := fun i => (xs i).Sublist w)
          (by simpa [List.ofFn_succ] using h) (fun j => j.elim0) i,
        by simp [List.ofFn_succ]⟩
  | succ n ih =>
      simp only [List.ofFn_succ, List.flatten_cons] at h
      obtain ⟨first, tail, rfl, hf, ht⟩ := List.append_sublist_iff.mp h
      obtain ⟨ys, hys, rfl⟩ := ih (fun i => xs i.succ) (w := tail)
        (by simpa only [List.ofFn_succ, List.flatten_cons] using ht)
      refine ⟨Fin.cons (α := fun _ => List α) first ys, ?_, ?_⟩
      · exact fun i => Fin.cases (n := n + 1)
          (motive := fun j => (xs j).Sublist (Fin.cons (α := fun _ => List α) first ys j))
          (by simpa only [Fin.cons_zero] using hf)
          (fun j => by simpa only [Fin.cons_succ] using hys j) i
      · simp only [List.ofFn_cons, List.flatten_cons]

private theorem sublist_of_shuffle {α : Type*} {u v w : List α} (h : Shuffle u v w) :
    u.Sublist w := by
  obtain ⟨k, us, vs, rfl, rfl, rfl⟩ := h
  exact List.sublist_flatten_iff.2 ⟨List.ofFn us, rfl, fun i hi =>
    let h : i < k + 1 := by simpa only [List.length_ofFn] using hi
    by simpa only [List.getElem_ofFn, List.getElem?_ofFn, dif_pos h, Option.getD_some]
      using List.sublist_append_left (us ⟨i, h⟩) (vs ⟨i, h⟩)⟩

private theorem ideal_superword {α : Type*} {L : Language α} (hL : ShuffleIdeal L)
    {u w : List α} (hu : u ∈ L) (h : u.Sublist w) : w ∈ L :=
  (shuffle_of_sublist h).elim fun v hv => hL u hu v w hv

private theorem sublist_cycle {α : Type*} (alphabet : List α) (hcover : ∀ a, a ∈ alphabet)
    (w : List α) : w.Sublist (cycleWord alphabet w.length) :=
  match w with
  | [] => List.nil_sublist _
  | a :: tail => by
      simpa [cycleWord, List.replicate_succ] using
        (List.singleton_sublist.2 (hcover a)).append (sublist_cycle alphabet hcover tail)

end ArrighiStarFree.HalfLevel

open ArrighiStarFree.HalfLevel

theorem solution {α : Type*} [Fintype α] {m : ℕ} (hm : 1 ≤ m)
    (L : Fin m → Language α) (hL : ∀ i, ShuffleIdeal (L i))
    (alphabet : List α) (_hnodup : alphabet.Nodup) (hcover : ∀ a, a ∈ alphabet) :
    ShuffleIdeal (LanguageProduct L) ∧
    ((LanguageIntersection L).Nonempty ↔ (LanguageProduct L).Nonempty) ∧
    ((LanguageProduct L).Nonempty ↔ ∀ i, (L i).Nonempty) ∧
    (∀ i, (L i).Nonempty ↔ cycleWord alphabet (shortestLength (L i)) ∈ L i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  refine ⟨?_, ?_, ?_, ?_⟩

  · exact fun u ⟨xs, hxs, heq⟩ v w hw =>
      (extendPieces xs (by simpa only [heq] using sublist_of_shuffle hw)).elim
        fun ys ⟨hys, hwys⟩ =>
          ⟨ys, fun i => ideal_superword (hL i) (hxs i) (hys i), hwys⟩
  · exact ⟨fun ⟨w, hw⟩ => ⟨_, fun _ => w, hw, rfl⟩,
      fun ⟨w, xs, hxs, heq⟩ => ⟨w, fun i =>
        ideal_superword (hL i) (hxs i) (heq.symm ▸
          List.sublist_flatten_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩))⟩⟩
  · exact ⟨fun ⟨_, xs, hxs, _⟩ i => ⟨xs i, hxs i⟩,
      fun h => ⟨_, fun i => Classical.choose (h i),
        fun i => Classical.choose_spec (h i), rfl⟩⟩
  · exact fun i => ⟨fun ⟨w, hw⟩ =>
        let hn : {k : ℕ | ∃ u ∈ L i, u.length = k}.Nonempty := ⟨w.length, w, hw, rfl⟩
        (Nat.sInf_mem hn).elim fun u ⟨hu, hlen⟩ =>
          ideal_superword (hL i) hu (by simpa only [shortestLength, ← hlen] using sublist_cycle alphabet hcover u),
      fun h => ⟨_, h⟩⟩
