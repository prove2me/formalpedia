-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_nu_eq_1_le_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:14:43.161864+00:00
-- url     : https://prove2.me/submissions/27585eb9-ed8c-4f30-950c-3eebce164b6f

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier
import Mathlib

open AirrOpenTuzaFrontier
set_option maxHeartbeats 1000000 in
theorem solution :
    ∀ (n : Nat) (G : SimpleGraph n),
      (∀ P : List (Triangle n), isPacking G P → P.length ≤ 1) →
      ∃ C : List (Edge n), isCover G C ∧ C.length ≤ 2 := by
  intro n G h1
  classical
  have memN : ∀ (e : Edge n) (T : Triangle n), e ∈ triEdges T ↔
      (e.u.val = T.a.val ∧ e.v.val = T.b.val) ∨ (e.u.val = T.b.val ∧ e.v.val = T.c.val) ∨
      (e.u.val = T.a.val ∧ e.v.val = T.c.val) := by
    intro e T
    rcases e with ⟨u, v, h⟩
    simp [triEdges, Fin.ext_iff]
  have edgeOf : ∀ (T : Triangle n) (e : Edge n), isTriangle G T → e ∈ triEdges T → isEdge G e := by
    intro T e hT he
    obtain ⟨g1, g2, g3⟩ := hT
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact g1
    · exact g2
    · exact g3
  have share : ∀ T1 T2 : Triangle n, isTriangle G T1 → isTriangle G T2 →
      ∃ e ∈ triEdges T1, e ∈ triEdges T2 := by
    intro T1 T2 h1' h2'
    by_contra hc
    push_neg at hc
    have hp : isPacking G [T1, T2] := by
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact h1'
        · exact h2'
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        exact hc
    have := h1 _ hp
    simp at this
  by_cases hex : ∃ t, isTriangle G t
  swap
  · push_neg at hex
    exact ⟨[], ⟨by simp, fun t ht => absurd ht (hex t)⟩, by simp⟩
  obtain ⟨t0, ht0⟩ := hex
  obtain ⟨eab, hab1, hab2⟩ : ∃ e : Edge n, e.u = t0.a ∧ e.v = t0.b := ⟨⟨t0.a, t0.b, t0.hab⟩, rfl, rfl⟩
  obtain ⟨ebc, hbc1, hbc2⟩ : ∃ e : Edge n, e.u = t0.b ∧ e.v = t0.c := ⟨⟨t0.b, t0.c, t0.hbc⟩, rfl, rfl⟩
  obtain ⟨eac, hac1, hac2⟩ : ∃ e : Edge n, e.u = t0.a ∧ e.v = t0.c :=
    ⟨⟨t0.a, t0.c, Nat.lt_trans t0.hab t0.hbc⟩, rfl, rfl⟩
  have mab : eab ∈ triEdges t0 := by rw [memN]; left; exact ⟨by rw [hab1], by rw [hab2]⟩
  have mbc : ebc ∈ triEdges t0 := by rw [memN]; right; left; exact ⟨by rw [hbc1], by rw [hbc2]⟩
  have mac : eac ∈ triEdges t0 := by rw [memN]; right; right; exact ⟨by rw [hac1], by rw [hac2]⟩
  have Gab := edgeOf _ _ ht0 mab
  have Gbc := edgeOf _ _ ht0 mbc
  have Gac := edgeOf _ _ ht0 mac
  have in0 : ∀ T, isTriangle G T → eab ∈ triEdges T ∨ ebc ∈ triEdges T ∨ eac ∈ triEdges T := by
    intro T hT
    obtain ⟨e, he0, he⟩ := share t0 T ht0 hT
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he0
    have hab' : eab = ⟨t0.a, t0.b, t0.hab⟩ := by cases eab; simp_all
    have hbc' : ebc = ⟨t0.b, t0.c, t0.hbc⟩ := by cases ebc; simp_all
    have hac' : eac = ⟨t0.a, t0.c, Nat.lt_trans t0.hab t0.hbc⟩ := by cases eac; simp_all
    rcases he0 with rfl | rfl | rfl
    · left; rw [hab']; exact he
    · right; left; rw [hbc']; exact he
    · right; right; rw [hac']; exact he
  have cov2 : ∀ e1 e2 : Edge n, isEdge G e1 → isEdge G e2 →
      (∀ T, isTriangle G T → e1 ∈ triEdges T ∨ e2 ∈ triEdges T) →
      ∃ C : List (Edge n), isCover G C ∧ C.length ≤ 2 := by
    intro e1 e2 g1 g2 hT
    refine ⟨[e1, e2], ⟨?_, fun T hT' => ?_⟩, by simp⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact g1
      · exact g2
    · rcases hT T hT' with h | h
      · exact ⟨e1, h, by simp⟩
      · exact ⟨e2, h, by simp⟩
  by_cases H1 : ∀ T, isTriangle G T → eab ∈ triEdges T ∨ eac ∈ triEdges T
  · exact cov2 _ _ Gab Gac H1
  by_cases H2 : ∀ T, isTriangle G T → eab ∈ triEdges T ∨ ebc ∈ triEdges T
  · exact cov2 _ _ Gab Gbc H2
  by_cases H3 : ∀ T, isTriangle G T → eac ∈ triEdges T ∨ ebc ∈ triEdges T
  · exact cov2 _ _ Gac Gbc H3
  push_neg at H1 H2 H3
  obtain ⟨T1, hT1, n1a, n1b⟩ := H1
  obtain ⟨T2, hT2, n2a, n2b⟩ := H2
  obtain ⟨T3, hT3, n3a, n3b⟩ := H3
  have m1 : ebc ∈ triEdges T1 := by
    rcases in0 T1 hT1 with h | h | h
    · exact absurd h n1a
    · exact h
    · exact absurd h n1b
  have m2 : eac ∈ triEdges T2 := by
    rcases in0 T2 hT2 with h | h | h
    · exact absurd h n2a
    · exact absurd h n2b
    · exact h
  have m3 : eab ∈ triEdges T3 := by
    rcases in0 T3 hT3 with h | h | h
    · exact h
    · exact absurd h n3b
    · exact absurd h n3a
  obtain ⟨e', he'1, he'u, he'v⟩ : ∃ e' : Edge n, e' ∈ triEdges T1 ∧ e'.u.val ≠ t0.b.val ∧
      e'.v.val ≠ t0.b.val := by
    have q1 := T1.hab
    have q2 := T1.hbc
    have q3 := t0.hbc
    rw [memN, hbc1, hbc2] at m1
    rcases m1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨T1.b, T1.c, T1.hbc⟩, by simp [triEdges], by simp; omega, by simp; omega⟩
    · exact ⟨⟨T1.a, T1.c, Nat.lt_trans T1.hab T1.hbc⟩, by simp [triEdges], by simp; omega, by simp; omega⟩
    · exact ⟨⟨T1.b, T1.c, T1.hbc⟩, by simp [triEdges], by simp; omega, by simp; omega⟩
  refine cov2 eab e' Gab (edgeOf _ _ hT1 he'1) ?_
  intro T hT
  by_contra hno
  push_neg at hno
  obtain ⟨hn1, hn2⟩ := hno
  have hx := in0 T hT
  obtain ⟨f1, f1a, f1b⟩ := share T1 T2 hT1 hT2
  obtain ⟨f2, f2a, f2b⟩ := share T1 T3 hT1 hT3
  obtain ⟨f3, f3a, f3b⟩ := share T T3 hT hT3
  have memV : ∀ (e : Edge n) (T : Triangle n), e ∈ triEdges T ↔
      ((e.u.val = T.a.val ∨ e.u.val = T.b.val ∨ e.u.val = T.c.val) ∧
       (e.v.val = T.a.val ∨ e.v.val = T.b.val ∨ e.v.val = T.c.val)) := by
    intro e T
    rw [memN]
    have := e.hlt; have := T.hab; have := T.hbc
    omega
  have va := congrArg Fin.val hab1; have vb := congrArg Fin.val hab2
  have vb' := congrArg Fin.val hbc1; have vc := congrArg Fin.val hbc2
  have va' := congrArg Fin.val hac1; have vc' := congrArg Fin.val hac2
  have o1 := t0.hab; have o2 := t0.hbc
  simp only [memV] at m1 m2 m3 he'1 hn1 hn2 n1b n2b n3a f1a f1b f2a f2b f3a f3b hx
  clear n1a n2a n3b memV memN in0 share edgeOf cov2 Gab Gbc Gac mab mbc mac
  -- third vertices
  obtain ⟨x, hx1, hx2, hT1v⟩ : ∃ x : ℕ, x ≠ t0.b.val ∧ x ≠ t0.c.val ∧ ∀ v : ℕ,
      (v = T1.a.val ∨ v = T1.b.val ∨ v = T1.c.val) ↔ (v = t0.b.val ∨ v = t0.c.val ∨ v = x) := by
    clear m2 m3 he'1 hn1 hn2 n1b n2b n3a f1a f1b f2a f2b f3a f3b hx; have := T1.hab; have := T1.hbc
    refine ⟨T1.a.val + T1.b.val + T1.c.val - t0.b.val - t0.c.val, by omega, by omega, fun v => by omega⟩
  obtain ⟨y, hy1, hy2, hT2v⟩ : ∃ y : ℕ, y ≠ t0.a.val ∧ y ≠ t0.c.val ∧ ∀ v : ℕ,
      (v = T2.a.val ∨ v = T2.b.val ∨ v = T2.c.val) ↔ (v = t0.a.val ∨ v = t0.c.val ∨ v = y) := by
    clear m1 m3 he'1 hn1 hn2 n1b n2b n3a f1a f1b f2a f2b f3a f3b hx; have := T2.hab; have := T2.hbc
    refine ⟨T2.a.val + T2.b.val + T2.c.val - t0.a.val - t0.c.val, by omega, by omega, fun v => by omega⟩
  obtain ⟨z, hz1, hz2, hT3v⟩ : ∃ z : ℕ, z ≠ t0.a.val ∧ z ≠ t0.b.val ∧ ∀ v : ℕ,
      (v = T3.a.val ∨ v = T3.b.val ∨ v = T3.c.val) ↔ (v = t0.a.val ∨ v = t0.b.val ∨ v = z) := by
    clear m1 m2 he'1 hn1 hn2 n1b n2b n3a f1a f1b f2a f2b f3a f3b hx; have := T3.hab; have := T3.hbc
    refine ⟨T3.a.val + T3.b.val + T3.c.val - t0.a.val - t0.b.val, by omega, by omega, fun v => by omega⟩
  rw [hT1v, hT1v] at n1b he'1 f1a f2a
  rw [hT2v, hT2v] at n2b f1b
  rw [hT3v, hT3v] at n3a f2b f3b
  have := f1.hlt; have := f2.hlt; have := f3.hlt; have := e'.hlt
  have hxa : x ≠ t0.a.val := by clear m1 m2 m3 he'1 hn1 hn2 n2b n3a f1a f1b f2a f2b f3a f3b hx; omega
  have hyb : y ≠ t0.b.val := by clear m1 m2 m3 he'1 hn1 hn2 n1b n3a f1a f1b f2a f2b f3a f3b hx; omega
  have hzc : z ≠ t0.c.val := by clear m1 m2 m3 he'1 hn1 hn2 n1b n2b f1a f1b f2a f2b f3a f3b hx; omega
  have hxy : x = y := by clear m1 m2 m3 he'1 hn1 hn2 n1b n2b n3a f2a f2b f3a f3b hx; omega
  have hxz : x = z := by clear m1 m2 m3 he'1 hn1 hn2 n1b n2b n3a f1a f1b f3a f3b hx; omega
  subst hxy hxz
  have he' : (e'.u.val = t0.c.val ∧ e'.v.val = x) ∨ (e'.u.val = x ∧ e'.v.val = t0.c.val) := by
    clear m1 m2 m3 hn1 hn2 n1b n2b n3a f1a f1b f2a f2b f3a f3b hx; omega
  clear f1a f1b f2a f2b n1b n2b n3a hT1v hT2v hT3v m1 m2 m3 he'1
  have := T.hab; have := T.hbc
  omega
