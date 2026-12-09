-- Prove2me | solution 1 for Cycbp.runTime_three_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:08.268138+00:00
-- url     : https://prove2.me/submissions/389b52fb-27c9-445b-8eca-71a607c40078

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open SimpleGraph

namespace Cycbp

variable {V : Type*} {G : SimpleGraph V}

theorem proc_succ (k i : ℕ) (G : SimpleGraph V) :
    proc k G (i + 1) = step k (proc k G i) := by
  simp [proc, Function.iterate_succ_apply']

theorem adj_proc_succ_of_adj {i : ℕ} {x y : V} (h : (proc 3 G i).Adj x y) :
    (proc 3 G (i + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inl h

theorem hasKPath_three_of_adj_adj {H : SimpleGraph V} {x y z : V}
    (h1 : H.Adj x z) (h2 : H.Adj z y) (hxy : x ≠ y) : HasKPath H 3 x y := by
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, rfl⟩
  have hxz := H.ne_of_adj h1
  have hzy := H.ne_of_adj h2
  simp [hxz, hzy, hxy]

/-- After `i` rounds, any two distinct vertices joined in `G` by a path of
length at most `2 ^ i` are adjacent: each round can halve the remaining path
length, by splitting the path at its midpoint vertex. -/
theorem adj_proc_of_isPath_le : ∀ (i : ℕ) {x y : V} (p : G.Walk x y),
    p.IsPath → p.length ≤ 2 ^ i → x ≠ y → (proc 3 G i).Adj x y := by
  intro i
  induction i with
  | zero =>
    intro x y p _hp hl hne
    have hlen1 : p.length = 1 := by
      have hpos : 0 < p.length := by
        by_contra h
        push Not at h
        apply hne
        have e1 : p.getVert 0 = x := Walk.getVert_zero p
        have e2 : p.getVert p.length = y := Walk.getVert_length p
        rw [Nat.eq_zero_of_le_zero h] at e2
        exact e1.symm.trans e2
      simp at hl
      omega
    have hadj := p.adj_getVert_succ (show 0 < p.length by omega)
    simp only [Walk.getVert_zero, ← hlen1, zero_add, Walk.getVert_length] at hadj
    exact hadj
  | succ i ih =>
    intro x y p hp hl hne
    by_cases hle : p.length ≤ 2 ^ i
    · exact adj_proc_succ_of_adj (ih p hp hle hne)
    · push Not at hle
      have hpow_pos : 0 < 2 ^ i := pow_pos (by norm_num) i
      have hpow_succ : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
      set z := p.getVert (2 ^ i) with hz
      have hxz : x ≠ z := by
        intro h
        have hz_eq : p.getVert (2 ^ i) = x := h.symm
        have h0 := (hp.getVert_eq_start_iff hle.le).mp hz_eq
        omega
      have hzy : z ≠ y := by
        intro h
        have hlen := (hp.getVert_eq_end_iff hle.le).mp h
        omega
      have ht1 : (p.take (2 ^ i)).length = 2 ^ i := by
        simp [Walk.take_length, min_eq_left hle.le]
      have hadj1 : (proc 3 G i).Adj x z :=
        ih (p.take (2 ^ i)) (hp.take _) (by rw [ht1]) hxz
      have ht2 : (p.drop (2 ^ i)).length ≤ 2 ^ i := by
        simp only [Walk.drop_length]
        omega
      have hadj2 : (proc 3 G i).Adj z y :=
        ih (p.drop (2 ^ i)) (hp.drop _) ht2 hzy
      rw [proc_succ]
      exact Or.inr ⟨hne, hasKPath_three_of_adj_adj hadj1 hadj2 hne⟩

theorem reachable_of_reachable_step {H : SimpleGraph V} {x y : V}
    (h : (step 3 H).Reachable x y) : H.Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _p ih =>
    rcases hadj with hadj | ⟨-, ⟨q, -, -⟩⟩
    · exact SimpleGraph.Reachable.trans (⟨Walk.cons hadj Walk.nil⟩ : H.Reachable _ _) ih
    · exact SimpleGraph.Reachable.trans (⟨q⟩ : H.Reachable _ _) ih

theorem reachable_of_reachable_proc : ∀ (i : ℕ) {x y : V},
    (proc 3 G i).Reachable x y → G.Reachable x y := by
  intro i
  induction i with
  | zero => intro x y h; exact h
  | succ i ih =>
    intro x y h
    rw [proc_succ] at h
    exact ih (reachable_of_reachable_step h)

end Cycbp

open Cycbp

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    runTime 3 G ≤ Nat.clog 2 (n - 1) := by
  set t := Nat.clog 2 (n - 1) with ht
  have hstable : proc 3 G t = proc 3 G (t + 1) := by
    rw [Cycbp.proc_succ]
    ext x y
    constructor
    · intro h
      exact Or.inl h
    · intro hstep
      rcases hstep with h | ⟨hne, hpath⟩
      · exact h
      · obtain ⟨q, -, -⟩ := hpath
        have hreach_G : G.Reachable x y :=
          Cycbp.reachable_of_reachable_proc t ⟨q⟩
        obtain ⟨p, hp⟩ := hreach_G.exists_isPath
        have hlen_le : p.length ≤ 2 ^ t := by
          have h1 : p.length < Fintype.card (Fin n) := hp.length_lt
          simp only [Fintype.card_fin] at h1
          have h2 : n - 1 ≤ 2 ^ t := by
            rw [ht]
            exact Nat.le_pow_clog (by norm_num) (n - 1)
          omega
        exact Cycbp.adj_proc_of_isPath_le t p hp hlen_le hne
  have hmem : t ∈ {i | proc 3 G i = proc 3 G (i + 1)} := hstable
  exact Nat.sInf_le hmem
