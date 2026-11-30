-- Prove2me | Definitions.hex_c0.hex_94.Def_KCF_Two_A
-- name    : KCF_Two_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:43:25.764002+00:00
-- url     : https://prove2.me/theorems/c09485ee-2e3f-5580-962f-96fab637a022
-- title:
--   Singleton propagation from an arbitrary state
-- statement:
--   Facts about singleton propagation (the process of Lemma 3.2) started from an arbitrary propagation state $s=(S,L)$ rather than from the initial state.
--
--   1. **Soundness.** If $\varphi$ is a residual coloring of $s$ (every remaining vertex $v\in S$ has $\varphi(v)\in L(v)$ and adjacent remaining vertices get distinct colours), then every state $t$ reachable from $s$ still admits $\varphi$ as a residual coloring, and $t$ has no empty list.
--   2. **Extension.** Conversely, a residual coloring of a reachable state $t$ extends to a residual coloring of $s$ by giving each removed vertex its unique remaining colour.
--   3. **Closedness.** In a terminal state without empty lists every remaining list has at least two colours.
--   4. A residual coloring of the initial state is exactly a proper list coloring of the instance.
--
--   These facts drive the correctness proof of the polynomial-time 2-list-coloring algorithm.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_e0.hex_8e.Def_KColoringFaster_ListBootstrap_Normalization

open Classical

namespace KColoringFaster.ListBootstrap.Two
open KColoringFaster.ListBootstrap

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem reachInd (P : PropState n → Prop) (s : PropState n) (h0 : P s)
    (hstep : ∀ u t, P u → PropStep G u t → P t) : ∀ m t, PropReach G s m t → P t := by
  intro m; induction m with
  | zero => intro t ht; rw [show t = s from ht]; exact h0
  | succ m ih => rintro t ⟨u, hu, hst⟩; exact hstep u t (ih u hu) hst

theorem step_S {u t : PropState n} (h : PropStep G u t) : t.S ⊆ u.S := by
  obtain ⟨_, v, _, c0, _, hS, _⟩ := h; rw [hS]; exact Finset.erase_subset _ _

theorem step_L {u t : PropState n} (h : PropStep G u t) : ∀ w, t.L w ⊆ u.L w := by
  obtain ⟨_, v, _, c0, _, _, hL⟩ := h
  intro w; rw [hL]; dsimp only; split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

theorem sound (s : PropState n) (φ : Fin n → ℕ) (hφ : IsResidualColoringOf G s φ) :
    ∀ m t, PropReach G s m t → t.S ⊆ s.S ∧ ∀ v ∈ t.S, φ v ∈ t.L v := by
  apply reachInd G (fun t => t.S ⊆ s.S ∧ ∀ v ∈ t.S, φ v ∈ t.L v) s ⟨le_rfl, hφ.1⟩
  rintro u t ⟨hu1, hu2⟩ hst
  have hS := step_S G hst
  obtain ⟨_, v, hv, c0, hc0, hSt, hL⟩ := hst
  have hcv : φ v = c0 := by have := hu2 v hv; rw [hc0] at this; simpa using this
  refine ⟨hS.trans hu1, fun w hw => ?_⟩
  have hwu : w ∈ u.S := hS hw
  rw [hL]; dsimp only; split_ifs with h
  · rw [Finset.mem_sdiff, Finset.mem_singleton, ← hcv]
    exact ⟨hu2 w hwu, (hφ.2 v (hu1 hv) w (hu1 hwu) h.2).symm⟩
  · exact hu2 w hwu

theorem sound_res (s : PropState n) (φ : Fin n → ℕ) (hφ : IsResidualColoringOf G s φ) (m : ℕ)
    (t : PropState n) (ht : PropReach G s m t) : IsResidualColoringOf G t φ ∧ ¬ t.HasEmpty := by
  obtain ⟨h1, h2⟩ := sound G s φ hφ m t ht
  refine ⟨⟨h2, fun u hu w hw huw => hφ.2 u (h1 hu) w (h1 hw) huw⟩, ?_⟩
  rintro ⟨v, hv, he⟩; have := h2 v hv; rw [he] at this; simp at this

def JR (s t : PropState n) : Prop :=
  t.S ⊆ s.S ∧ (∀ w, t.L w ⊆ s.L w) ∧
  ∀ u ∈ s.S, u ∉ t.S → (∃ col, t.L u = {col}) ∧ ∀ w ∈ s.S, G.Adj u w → Disjoint (t.L u) (t.L w)

theorem jr (s : PropState n) : ∀ m t, PropReach G s m t → JR G s t := by
  apply reachInd G (JR G s) s ⟨le_rfl, fun _ => le_rfl, fun u hu h => absurd hu h⟩
  rintro u t ⟨hu1, hu2, hu3⟩ hst
  have hS := step_S G hst
  have hsub := step_L G hst
  obtain ⟨_, v, hv, c0, hc0, hSt, hL⟩ := hst
  have hLv : t.L v = {c0} := by
    rw [hL]; dsimp only; rw [if_neg (fun h => G.irrefl h.2), hc0]
  refine ⟨hS.trans hu1, fun w => (hsub w).trans (hu2 w), fun x hxs hx => ?_⟩
  rw [hSt, Finset.mem_erase, not_and_or, not_not] at hx
  rcases hx with hx | hx
  · subst hx
    refine ⟨⟨c0, hLv⟩, fun w hws hw => ?_⟩
    rw [hLv]
    by_cases hwS : w ∈ u.S
    · rw [hL]; dsimp only; rw [if_pos ⟨hwS, hw⟩]
      exact Finset.disjoint_singleton_left.mpr (by simp)
    · have := (hu3 w hws hwS).2 x (hu1 hv) hw.symm
      rw [hc0] at this
      exact (Finset.disjoint_of_subset_left (hsub w) this).symm
  · obtain ⟨⟨col, hcol⟩, hdis⟩ := hu3 x hxs hx
    have hLx : t.L x = {col} := by
      rw [hL]; dsimp only; rw [if_neg (fun h => hx h.1), hcol]
    refine ⟨⟨col, hLx⟩, fun w hws hw => ?_⟩
    rw [hLx, ← hcol]
    exact Finset.disjoint_of_subset_right (hsub w) (hdis w hws hw)

theorem extend (s : PropState n) (m : ℕ) (t : PropState n) (ht : PropReach G s m t)
    (ψ : Fin n → ℕ) (hψ : IsResidualColoringOf G t ψ) : ∃ φ, IsResidualColoringOf G s φ := by
  obtain ⟨h1, h2, h3⟩ := jr G s m t ht
  let φ : Fin n → ℕ := fun w => if w ∈ t.S then ψ w else
    (if h : ∃ col, t.L w = {col} then Classical.choose h else 0)
  have mem : ∀ w ∈ s.S, φ w ∈ t.L w := by
    intro w hw
    by_cases h : w ∈ t.S
    · simp only [φ, if_pos h]; exact hψ.1 w h
    · have he := (h3 w hw h).1
      simp only [φ, if_neg h, dif_pos he]
      have hs := Classical.choose_spec he
      generalize Classical.choose he = c at hs ⊢
      rw [hs]; exact Finset.mem_singleton_self c
  refine ⟨φ, fun w hw => h2 w (mem w hw), fun u hu w hw huw => ?_⟩
  by_cases hut : u ∈ t.S
  · by_cases hwt : w ∈ t.S
    · simp only [φ, if_pos hut, if_pos hwt]; exact hψ.2 u hut w hwt huw
    · intro heq
      have hd := (h3 w hw hwt).2 u hu huw.symm
      have := mem u hu; rw [heq] at this
      exact Finset.disjoint_left.mp hd (mem w hw) this
  · intro heq
    have hd := (h3 u hu hut).2 w hw huw
    have := mem w hw; rw [← heq] at this
    exact Finset.disjoint_left.mp hd (mem u hu) this

theorem two_le_card (t : PropState n) (hT : t.IsTerminal) (hE : ¬ t.HasEmpty) :
    ∀ w ∈ t.S, 2 ≤ (t.L w).card := by
  intro w hw
  have hS : ¬ t.HasSingleton := hT.resolve_left hE
  by_contra hc
  rcases Nat.lt_succ_iff.mp (not_le.mp hc) |>.lt_or_eq with h | h
  · exact hE ⟨w, hw, Finset.card_eq_zero.mp (by omega)⟩
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
    exact hS ⟨w, hw, c, hc⟩

theorem res_init (L : Fin n → Finset ℕ) (φ : Fin n → ℕ) :
    IsResidualColoringOf G (PropState.init L) φ ↔ IsListColoringOf G L φ := by
  simp only [IsResidualColoringOf, IsListColoringOf, PropState.init, Finset.mem_univ, true_implies]

end KColoringFaster.ListBootstrap.Two


