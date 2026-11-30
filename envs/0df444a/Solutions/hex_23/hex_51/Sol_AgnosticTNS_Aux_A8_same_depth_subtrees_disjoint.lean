-- Prove2me | solution 1 for AgnosticTNS.Aux.A8.same_depth_subtrees_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:07.946227+00:00
-- url     : https://prove2.me/submissions/b69b982c-77b5-4b9b-9286-11a460925f2b

import Mathlib
open Classical
namespace AgnosticTNS.Aux.A8pf

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma tri (hT : T.IsTree) (a b c : Fin n) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin n} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : Fin n} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma exists_fst (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ c, T.Adj a c ∧ T.dist c u = m := by
  rw [SimpleGraph.dist_comm] at h
  obtain ⟨c, hc, hd⟩ := exists_pen hT h
  exact ⟨c, hc.symm, by rw [SimpleGraph.dist_comm]; exact hd⟩

lemma dist_ne_of_adj (hT : T.IsTree) (ℓ : Fin n) {u w : Fin n} (h : T.Adj u w) :
    T.dist ℓ u ≠ T.dist ℓ w := by
  intro heq
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist ℓ u
  have pp := p.isPath_of_length_eq_dist hp
  by_cases hw : w ∈ p.support
  · have hlt := p.length_takeUntil_lt_length hw h.ne.symm
    have := SimpleGraph.dist_le (p.takeUntil w hw)
    omega
  · have hq := pp.concat hw h
    obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w
    have pp2 := p2.isPath_of_length_eq_dist hp2
    have := (hT.isAcyclic.subsingleton_path ℓ w).elim ⟨_, hq⟩ ⟨_, pp2⟩
    have hl := congrArg (fun q : T.Path ℓ w => q.1.length) this
    simp only [SimpleGraph.Walk.length_concat] at hl
    omega

lemma parent_unique' (hT : T.IsTree) (ℓ : Fin n) {u w1 w2 : Fin n} (h1 : T.Adj w1 u)
    (h2 : T.Adj w2 u) (e1 : T.dist ℓ w1 + 1 = T.dist ℓ u) (e2 : T.dist ℓ w2 + 1 = T.dist ℓ u) :
    w1 = w2 := by
  obtain ⟨p1, hp1⟩ := hT.connected.exists_walk_length_eq_dist ℓ w1
  obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w2
  have nu1 : u ∉ p1.support := by
    intro hu
    have := SimpleGraph.dist_le (p1.takeUntil u hu)
    have := p1.length_takeUntil_le_length hu
    omega
  have nu2 : u ∉ p2.support := by
    intro hu
    have := SimpleGraph.dist_le (p2.takeUntil u hu)
    have := p2.length_takeUntil_le_length hu
    omega
  have q1 := (p1.isPath_of_length_eq_dist hp1).concat nu1 h1
  have q2 := (p2.isPath_of_length_eq_dist hp2).concat nu2 h2
  have := (hT.isAcyclic.subsingleton_path ℓ u).elim ⟨_, q1⟩ ⟨_, q2⟩
  have he : p1.concat h1 = p2.concat h2 := congrArg Subtype.val this
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

/-- ancestor uniqueness -/
lemma anc_unique (hT : T.IsTree) (ℓ : Fin n) : ∀ (m : ℕ) (u a b : Fin n),
    T.dist a u = m → T.dist b u = m → T.dist ℓ a = T.dist ℓ b →
    T.dist ℓ u = T.dist ℓ a + m → a = b := by
  intro m
  induction m with
  | zero =>
    intro u a b ha hb _ _
    rw [dist_zero_iff hT] at ha hb; rw [ha, hb]
  | succ m ih =>
    intro u a b ha hb hab hu
    obtain ⟨wa, hwa, hda⟩ := exists_pen hT ha
    obtain ⟨wb, hwb, hdb⟩ := exists_pen hT hb
    have t1 := tri hT ℓ a wa
    have t2 := tri hT ℓ wa u
    rw [dist_adj hwa] at t2
    have t3 := tri hT ℓ b wb
    have t4 := tri hT ℓ wb u
    rw [dist_adj hwb] at t4
    have ea : T.dist ℓ wa + 1 = T.dist ℓ u := by omega
    have eb : T.dist ℓ wb + 1 = T.dist ℓ u := by omega
    have hw := parent_unique' hT ℓ hwa hwb ea eb
    subst hw
    exact ih wa a b hda hdb hab (by omega)


end AgnosticTNS.Aux.A8pf

open AgnosticTNS.Aux.A8pf in
theorem solution {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (ℓ u v : Fin n)
    (hdepth : T.dist ℓ u = T.dist ℓ v) (huv : u ≠ v) :
    Disjoint (Finset.univ.filter fun w => T.dist ℓ w = T.dist ℓ u + T.dist u w)
      (Finset.univ.filter fun w => T.dist ℓ w = T.dist ℓ v + T.dist v w) := by
  rw [Finset.disjoint_left]
  intro w hu hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact huv (anc_unique hT ℓ (T.dist u w) w u v rfl (by omega) hdepth hu)
