-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.trim_linkage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:05.942084+00:00
-- url     : https://prove2.me/submissions/cbe6b810-a4a7-419f-82be-5aeafc42caa6

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

open RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_trim_aux

variable {V : Type} [DecidableEq V]

/-- suffix starting at the last element in `S` -/
def dls (S : Finset V) : List V → List V
  | [] => []
  | x :: xs => if xs.any (fun y => decide (y ∈ S)) then dls S xs else x :: xs

/-- prefix ending at the first element in `T` -/
def ttf (T : Finset V) : List V → List V
  | [] => []
  | x :: xs => if x ∈ T then [x] else x :: ttf T xs

theorem dls_spec (S : Finset V) : ∀ (p : List V), (∃ y ∈ p, y ∈ S) →
    ∃ x xs, dls S p = x :: xs ∧ x ∈ S ∧ (∀ y ∈ xs, y ∉ S) ∧ (x :: xs) <:+ p
  | [], h => by simp at h
  | a :: as, h => by
    by_cases hany : as.any (fun y => decide (y ∈ S)) = true
    · have h2 : ∃ y ∈ as, y ∈ S := by simpa [List.any_eq_true] using hany
      obtain ⟨x, xs, h1, h3, h4, h5⟩ := dls_spec S as h2
      refine ⟨x, xs, ?_, h3, h4, h5.trans (List.suffix_cons a as)⟩
      simp only [dls, hany, if_true]; exact h1
    · have hno : ∀ y ∈ as, y ∉ S := by
        intro y hy hyS; apply hany; rw [List.any_eq_true]; exact ⟨y, hy, by simp [hyS]⟩
      refine ⟨a, as, ?_, ?_, hno, List.suffix_refl _⟩
      · simp only [dls]; rw [if_neg hany]
      · obtain ⟨y, hy, hyS⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hyS
        · exact absurd hyS (hno y hy)

theorem ttf_spec (T : Finset V) : ∀ (q : List V), (∃ y ∈ q, y ∈ T) →
    ∃ ys t, ttf T q = ys ++ [t] ∧ t ∈ T ∧ (∀ y ∈ ys, y ∉ T) ∧ ttf T q <+: q
  | [], h => by simp at h
  | a :: as, h => by
    by_cases ha : a ∈ T
    · refine ⟨[], a, by simp [ttf, ha], ha, by simp, ?_⟩
      simp only [ttf, ha, if_true]
      exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
    · have h2 : ∃ y ∈ as, y ∈ T := by
        obtain ⟨y, hy, hyT⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyT ha
        · exact ⟨y, hy, hyT⟩
      obtain ⟨ys, t, h1, h3, h4, h5⟩ := ttf_spec T as h2
      refine ⟨a :: ys, t, ?_, h3, ?_, ?_⟩
      · simp only [ttf, ha, if_false, h1, List.cons_append]
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact h4 y hy
      · simp only [ttf, ha, if_false]
        exact List.cons_prefix_cons.2 ⟨rfl, h5⟩

theorem mem_inner_of {p : List V} {v : V} (h : v ∈ RobertsonSeymour1986.GM5.ExGrid.inner p) :
    v ∈ p.tail ∧ v ∈ p.dropLast := by
  unfold RobertsonSeymour1986.GM5.ExGrid.inner at h
  refine ⟨List.mem_of_mem_dropLast h, ?_⟩
  rw [← List.tail_dropLast] at h
  exact List.mem_of_mem_tail h

/-- trimmed path -/
def trim (S T : Finset V) (p : List V) : List V := ttf T (dls S p)

theorem trim_spec (G : SimpleGraph V) (C S T : Finset V) (p : List V)
    (hp : Menger.IsABPath G (C ∪ S ∪ T) S T p) :
    IsCPath G C S T (trim S T p) ∧ trim S T p <:+: p := by
  obtain ⟨hne, hnd, hch, hU, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩⟩ := hp
  have hS : ∃ y ∈ p, y ∈ S := ⟨a, List.mem_of_mem_head? ha, haS⟩
  obtain ⟨x, xs, hd, hxS, hxs, hsuf⟩ := dls_spec S p hS
  have hT : ∃ y ∈ x :: xs, y ∈ T := by
    refine ⟨b, ?_, hbT⟩
    obtain ⟨pre, hpre⟩ := hsuf
    have hb' : p.getLast hne = b := by
      rw [List.getLast?_eq_some_getLast hne] at hb; exact Option.some.inj hb
    subst hpre
    rw [List.getLast_append_of_ne_nil hne (List.cons_ne_nil x xs)] at hb'
    rw [← hb']; exact List.getLast_mem _
  obtain ⟨ys, t, ht, htT, hys, hpre⟩ := ttf_spec T (x :: xs) hT
  have htrim : trim S T p = ys ++ [t] := by simp only [trim, hd, ht]
  have hpre' : ys ++ [t] <+: x :: xs := by rw [← ht]; exact hpre
  have hinf : trim S T p <:+: p := by
    rw [htrim]; exact hpre'.isInfix.trans hsuf.isInfix
  refine ⟨⟨⟨?_, hnd.sublist hinf.sublist, hch.infix hinf⟩, ?_, ?_, ?_⟩, hinf⟩
  · rw [htrim]; simp
  · refine ⟨x, ?_, hxS⟩
    rw [htrim]
    rcases List.prefix_cons_iff.1 hpre' with h | ⟨r, hr, _⟩
    · simp at h
    · rw [hr]; rfl
  · refine ⟨t, ?_, htT⟩
    rw [htrim]; simp
  · intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inner_of hv
    rw [htrim] at hv1 hv2
    rw [List.dropLast_concat] at hv2
    have hvT : v ∉ T := hys v hv2
    have hvS : v ∉ S := by
      rcases List.prefix_cons_iff.1 hpre' with h | ⟨r, hr, hr2⟩
      · simp at h
      · rw [hr] at hv1
        exact hxs v (hr2.subset hv1)
    have hvp : v ∈ p := hinf.subset (by rw [htrim]; exact List.mem_of_mem_dropLast (by
      rw [List.dropLast_concat]; exact hv2))
    have := hU v hvp
    simp only [Finset.mem_union] at this
    tauto

end ExGrid_trim_aux

theorem solution {V : Type} [DecidableEq V] (G : SimpleGraph V) (C S T : Finset V) (k : ℕ)
    (h : Menger.HasLinkage G (C ∪ S ∪ T) S T k) :
    ∃ L : List (List V), L.length = k ∧ IsLinkage G C S T L := by
  obtain ⟨L, hlen, hpaths, hdisj⟩ := h
  refine ⟨L.map (ExGrid_trim_aux.trim S T), by simp [hlen], ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (ExGrid_trim_aux.trim_spec G C S T q (hpaths q hq)).1
  · rw [List.pairwise_map]
    refine hdisj.imp_of_mem ?_
    intro p q hp hq hpq v hv hvq
    have h1 := (ExGrid_trim_aux.trim_spec G C S T p (hpaths p hp)).2
    have h2 := (ExGrid_trim_aux.trim_spec G C S T q (hpaths q hq)).2
    exact hpq v (h1.subset hv) (h2.subset hvq)
