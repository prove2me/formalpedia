-- Prove2me | solution 1 for VHC.YoungControl.clone_cross_preference
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:31:40.165787+00:00
-- url     : https://prove2.me/submissions/d2a72ac6-005a-4a8d-8d42-7127aa147ee0

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection

open VHC VHC.YoungControl

private def owner (N x : ℕ) := if x < 2 then x else (x-2)/N+2

private theorem owner_block {N s c x : ℕ} (hN : 0 < N) (hx : x ∈ cloneBlock N s c) :
    owner N x = c := by
  by_cases hc : c < 2
  · have he : x=c := by simpa [cloneBlock,hc] using hx
    subst x
    simp [owner,hc]
  · simp only [cloneBlock,if_neg hc,List.mem_map,List.mem_rotate,List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    unfold owner
    rw [if_neg (by omega)]
    have he : 2+(c-2)*N+i-2 = i+N*(c-2) := by rw [Nat.mul_comm N]; omega
    rw [he,Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hi]
    omega

private theorem joined_before {A B : List ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∉ A) (hyB : y ∈ B) : Prefers (A++B) x y := by
  refine ⟨List.mem_append_left _ hx,List.mem_append_right _ hyB,?_⟩
  rw [List.idxOf_append_of_mem hx,List.idxOf_append_of_notMem hy]
  have small := List.idxOf_lt_length_of_mem hx
  omega

theorem solution {N s a b x y : ℕ} (hN : 0<N) (hab : a ≠ b)
    (hx : x ∈ cloneBlock N s a) (hy : y ∈ cloneBlock N s b) (r : List ℕ) :
    Prefers (r.flatMap (cloneBlock N s)) x y ↔ Prefers r a b := by
  have ownerX := owner_block hN hx
  have ownerY := owner_block hN hy
  have memX (l : List ℕ) : x ∈ l.flatMap (cloneBlock N s) ↔ a ∈ l := by
    constructor
    · intro h
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
      exact ((owner_block hN hm).symm.trans ownerX) ▸ hu
    · exact fun h => List.mem_flatMap_of_mem h hx
  have memY (l : List ℕ) : y ∈ l.flatMap (cloneBlock N s) ↔ b ∈ l := by
    constructor
    · intro h
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
      exact ((owner_block hN hm).symm.trans ownerY) ▸ hu
    · exact fun h => List.mem_flatMap_of_mem h hy
  induction r with
  | nil => simp [Prefers]
  | cons u r ih =>
    by_cases hu : u=a
    · subst u
      have hya : y ∉ cloneBlock N s a := fun h => hab ((owner_block hN h).symm.trans ownerY)
      by_cases hb : b∈r
      · have hl := joined_before hx hya ((memY r).mpr hb)
        have hr : Prefers (a::r) a b := by
          refine ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hb,?_⟩
          simp [List.idxOf_cons,hab]
        exact iff_of_true hl hr
      · have hbn : b ∉ a::r := by simp [hab.symm,hb]
        exact iff_of_false (fun h => hbn ((memY _).mp h.2.1)) (fun h => hbn h.2.1)
    · by_cases hub : u=b
      · subst u
        have hxb : x ∉ cloneBlock N s b := fun h => hab (ownerX.symm.trans (owner_block hN h))
        have hn : ¬ Prefers (b::r) a b := by simp [Prefers]
        refine iff_of_false ?_ hn
        intro h
        have hm := (memX _).mp h.1
        have har : a∈r := (List.mem_cons.mp hm).resolve_left (Ne.symm hu)
        have hfirst := joined_before hy hxb ((memX r).mpr har)
        exact (Nat.not_lt_of_ge hfirst.2.2.le) h.2.2
      · have hnx : x ∉ cloneBlock N s u := fun h => hu ((owner_block hN h).symm.trans ownerX)
        have hny : y ∉ cloneBlock N s u := fun h => hub ((owner_block hN h).symm.trans ownerY)
        simpa [List.flatMap_cons,Prefers,hnx,hny,List.idxOf_append_of_notMem,
          List.idxOf_cons,hu,hub,Ne.symm hu,Ne.symm hub] using ih
