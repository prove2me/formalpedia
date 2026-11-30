-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.demands
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:18.442538+00:00
-- url     : https://prove2.me/submissions/b41ded9d-2a5e-40e7-b51f-cc5d943c2425

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_d9.hex_7d.Thm_RobertsonSeymour1986_GM5_ExGrid_lstep

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_demands_aux

theorem mem_cases {V : Type} (q : List V) (v : V) (hv : v ∈ q) :
    q.head? = some v ∨ q.getLast? = some v ∨ v ∈ ExGrid.inner q := by
  cases q with
  | nil => simp at hv
  | cons a rest =>
    rcases List.mem_cons.1 hv with h | h
    · left; simp [h]
    · by_cases hr : rest = []
      · subst hr; simp at h
      · have := List.dropLast_append_getLast hr
        rw [← this] at h
        rcases List.mem_append.1 h with h1 | h1
        · right; right; simpa [ExGrid.inner] using h1
        · right; left
          simp at h1
          rw [List.getLast?_cons, List.getLast?_eq_some_getLast hr]
          simp [h1]

theorem cpath_mem {V : Type} {G : SimpleGraph V} {C S T : Finset V} {q : List V}
    (hq : IsCPath G C S T q) {v : V} (hv : v ∈ q) : v ∈ S ∨ v ∈ T ∨ v ∈ C := by
  obtain ⟨_, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := hq
  rcases mem_cases q v hv with h | h | h
  · left; rw [ha] at h; cases h; exact haS
  · right; left; rw [hb] at h; cases h; exact hbT
  · right; right; exact hin v h

theorem cpath_restrict {V : Type} [DecidableEq V] {G : SimpleGraph V} {C S T : Finset V}
    {q p : List V} (hq : IsCPath G C S T q) (hav : ∀ v ∈ q, v ∉ p) :
    IsCPath G (C \ p.toFinset) (S \ p.toFinset) (T \ p.toFinset) q := by
  obtain ⟨h1, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := hq
  refine ⟨h1, ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩, ?_⟩
  · simp only [Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨haS, hav a (List.mem_of_mem_head? ha)⟩
  · simp only [Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨hbT, hav b (List.mem_of_mem_getLast? hb)⟩
  · intro v hv
    simp only [Finset.mem_sdiff, List.mem_toFinset]
    refine ⟨hin v hv, hav v ?_⟩
    have : v ∈ q.tail := List.mem_of_mem_dropLast hv
    exact List.mem_of_mem_tail this

theorem cpath_mono {V : Type} {G : SimpleGraph V} {C S T C' S' T' : Finset V} {q : List V}
    (hq : IsCPath G C' S' T' q) (hC : C' ⊆ C) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    IsCPath G C S T q := by
  obtain ⟨h1, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := hq
  exact ⟨h1, ⟨a, ha, hS haS⟩, ⟨b, hb, hT hbT⟩, fun v hv => hC (hin v hv)⟩

theorem kdem_pos (r M : ℕ) : 1 ≤ Kdem r M := by
  unfold Kdem; exact Nat.one_le_pow _ _ (by omega)

theorem kdem_step (r m : ℕ) (hr : 2 ≤ r) :
    cfac r * Kdem r m ≤ Kdem r (m + 1) ∧
      2 * m * Dcols r ^ 2 * (cfac r * Kdem r m) ≤ Kdem r (m + 1) := by
  have hd : 1 ≤ Dcols r := by
    unfold Dcols Nrows
    exact Nat.mul_pos (by positivity) (by positivity)
  have hd2 : 1 ≤ Dcols r ^ 2 := Nat.one_le_pow _ _ hd
  set d2 := Dcols r ^ 2
  set c := cfac r
  unfold Kdem
  set X := 2 * (m + 1) * d2 * c + 1
  set Y := 2 * m * d2 * c + 1
  have hYX : Y ≤ X := by
    simp only [X, Y]; gcongr; omega
  have hpow : Y ^ m ≤ X ^ m := Nat.pow_le_pow_left hYX m
  rw [pow_succ]
  have h1 : c ≤ X := by
    simp only [X]
    have : c ≤ 2 * (m + 1) * d2 * c := by
      calc c = 1 * 1 * 1 * c := by ring
        _ ≤ 2 * (m + 1) * d2 * c := by gcongr <;> omega
    omega
  have h2 : 2 * m * d2 * c ≤ X := by
    simp only [X]
    have : 2 * m * d2 * c ≤ 2 * (m + 1) * d2 * c := by gcongr; omega
    omega
  constructor
  · calc c * Y ^ m ≤ X * X ^ m := Nat.mul_le_mul h1 hpow
      _ = X ^ m * X := by ring
  · calc 2 * m * d2 * (c * Y ^ m) = (2 * m * d2 * c) * Y ^ m := by ring
      _ ≤ X * X ^ m := Nat.mul_le_mul h2 hpow
      _ = X ^ m * X := by ring

end ExGrid_demands_aux

open ExGrid_demands_aux in
theorem solution (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ¬ IsMinor (grid r) G) (M : ℕ) (C : Finset V) (S T : Fin M → Finset V)
    (F : Fin M → List (List V)) (hF : ∀ l, IsLinkage G C (S l) (T l) (F l))
    (hlen : ∀ l, Kdem r M ≤ (F l).length) :
    ∃ p : Fin M → List V, (∀ l, IsCPath G C (S l) (T l) (p l)) ∧
      ∀ l l', l ≠ l' → ∀ v ∈ p l, v ∉ p l' := by
  induction M generalizing C with
  | zero => exact ⟨Fin.elim0, fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩
  | succ m ih =>
    have hst := kdem_step r m hr
    have hPne : F 0 ≠ [] := by
      intro h; have := hlen 0; rw [h] at this; have := kdem_pos r (m + 1); simp at *; omega
    have hc : 0 < cfac r := by unfold cfac; omega
    obtain ⟨p, hpP, hfam⟩ := lstep r hr G hG C (S 0) (T 0) (F 0) (hF 0) hPne m
      (fun l => S l.succ) (fun l => T l.succ) (fun l => F l.succ) (fun l => hF l.succ)
      (cfac r * Kdem r m) (fun l => le_trans hst.1 (hlen l.succ))
      (by have := kdem_pos r m; unfold cfac; nlinarith)
      (le_trans (by have := hst.2; nlinarith) (hlen 0))
    choose L' hL'lk hL'len hL'av using hfam
    have hlk : ∀ l : Fin m, IsLinkage G (C \ p.toFinset) (S l.succ \ p.toFinset)
        (T l.succ \ p.toFinset) (L' l) := by
      intro l
      refine ⟨fun q hq => cpath_restrict ((hL'lk l).1 q hq) (hL'av l q hq), (hL'lk l).2⟩
    have hlen' : ∀ l : Fin m, Kdem r m ≤ (L' l).length := by
      intro l
      have := hL'len l
      exact Nat.le_of_mul_le_mul_left this hc
    obtain ⟨p', hp'c, hp'd⟩ := ih (C \ p.toFinset) (fun l => S l.succ \ p.toFinset)
      (fun l => T l.succ \ p.toFinset) L' hlk hlen'
    have hp0 : IsCPath G C (S 0) (T 0) p := (hF 0).1 p hpP
    have hsub : ∀ l : Fin m, IsCPath G C (S l.succ) (T l.succ) (p' l) := fun l =>
      cpath_mono (hp'c l) Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
    have havoid : ∀ l : Fin m, ∀ v ∈ p' l, v ∉ p := by
      intro l v hv hvp
      rcases cpath_mem (hp'c l) hv with h | h | h <;>
        · simp only [Finset.mem_sdiff, List.mem_toFinset] at h; exact h.2 hvp
    refine ⟨Fin.cons p p', ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ ?_ l
      · simpa using hp0
      · intro i; simpa using hsub i
    · intro l l' hne
      induction l using Fin.cases with
      | zero =>
        induction l' using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j => intro v hv hv'; simp at hv hv'; exact havoid j v hv' hv
      | succ i =>
        induction l' using Fin.cases with
        | zero => intro v hv hv'; simp at hv hv'; exact havoid i v hv hv'
        | succ j =>
          intro v hv hv'
          simp at hv hv'
          exact hp'd i j (fun h => hne (by rw [h])) v hv hv'
