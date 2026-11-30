-- Prove2me | Definitions.hex_a4.hex_88.Def_KCF_Two_B
-- name    : KCF_Two_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:03:46.749933+00:00
-- url     : https://prove2.me/theorems/a4888f76-e8ab-4394-b9ec-1d203fea58f6
-- title:
--   The ghost process of the 2-list-coloring algorithm
-- statement:
--   The abstract (ghost) process run by the polynomial-time 2-list-coloring algorithm. A state is a propagation state $c=(S,L)$. While $c$ has no empty list and $S\ne\emptyset$ (the state is *live*), one round takes the largest remaining vertex $v$, restricts its list to its smaller colour $a$, and runs singleton propagation to a terminal state; if that state has an empty list, it instead restricts $v$ to the larger colour $b$ and propagates.
--
--   For instances whose lists all have size at most $2$, the file proves:
--
--   1. a round preserves the invariant (lists contained in the input lists, and terminal unless an empty list occurs);
--   2. a round preserves residual colourability: $c$ has a residual coloring iff the result of the round does;
--   3. if the result has no empty list, the number of remaining vertices strictly decreases;
--   4. a non-live state has a residual coloring iff it has no empty list;
--   5. the terminal state of normalization has a residual coloring iff the instance is list-colourable.
--
--   Hence iterating rounds from the normalized instance decides list colourability after at most $n$ rounds.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_c0.hex_94.Def_KCF_Two_A
import Definitions.hex_3c.hex_91.Def_KCF_Norm_K

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Two

variable (I : ListInstance)

def ResCol (c : PropState I.n) : Prop := ∃ φ, IsResidualColoringOf I.G c φ

def Live2 (c : PropState I.n) : Prop := ¬ c.HasEmpty ∧ c.S.Nonempty

def Good2 (c : PropState I.n) : Prop := (∀ w, c.L w ⊆ I.L w) ∧ (¬ c.HasEmpty → c.IsTerminal)

def restrict (c : PropState I.n) (v : Fin I.n) (x : ℕ) : PropState I.n :=
  ⟨c.S, Function.update c.L v {x}⟩

theorem live_ne (c : PropState I.n) (h : Live2 I c) : (c.L (c.S.max' h.2)).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (fun e => h.1 ⟨_, Finset.max'_mem _ _, e⟩)

noncomputable def g2 (c : PropState I.n) : PropState I.n :=
  if h : Live2 I c then
    if (runF I (restrict I c (c.S.max' h.2) ((c.L (c.S.max' h.2)).min' (live_ne I c h)))).HasEmpty then
      runF I (restrict I c (c.S.max' h.2) ((c.L (c.S.max' h.2)).max' (live_ne I c h)))
    else runF I (restrict I c (c.S.max' h.2) ((c.L (c.S.max' h.2)).min' (live_ne I c h)))
  else c

noncomputable def remF2 : ℕ → PropState I.n → ℕ
  | 0, _ => 0
  | f + 1, c => if Live2 I c then remF2 f (g2 I c) + 1 else 0

theorem remF2_le : ∀ f c, remF2 I f c ≤ f
  | 0, _ => le_rfl
  | f + 1, c => by
    simp only [remF2]; split_ifs
    · have := remF2_le f (g2 I c); omega
    · omega

section trial
variable (c : PropState I.n) (v : Fin I.n) (x : ℕ)

theorem restrict_sub (hc : ∀ w, c.L w ⊆ I.L w) (hx : x ∈ c.L v) : ∀ w, (restrict I c v x).L w ⊆ I.L w := by
  intro w; by_cases h : w = v
  · subst h; simp only [restrict, Function.update_self]
    exact Finset.singleton_subset_iff.mpr (hc w hx)
  · simp only [restrict, Function.update_of_ne h]; exact hc w

theorem restrict_sub_c (hx : x ∈ c.L v) : ∀ w, (restrict I c v x).L w ⊆ c.L w := by
  intro w; by_cases h : w = v
  · subst h; simp only [restrict, Function.update_self]; exact Finset.singleton_subset_iff.mpr hx
  · simp only [restrict, Function.update_of_ne h]; exact le_rfl

theorem trial_back (hc : ∀ w, c.L w ⊆ I.L w) (hx : x ∈ c.L v)
    (h : ResCol I (runF I (restrict I c v x))) : ResCol I c := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨φ, hφ⟩ := extend I.G (restrict I c v x) _ _
    (runF_reach I _ (restrict_sub I c v x hc hx)) ψ hψ
  exact ⟨φ, fun w hw => restrict_sub_c I c v x hx w (hφ.1 w hw), hφ.2⟩

theorem trial_sound (hc : ∀ w, c.L w ⊆ I.L w) (hx : x ∈ c.L v) (φ : Fin I.n → ℕ)
    (hφ : IsResidualColoringOf I.G c φ) (hv : φ v = x) :
    IsResidualColoringOf I.G (runF I (restrict I c v x)) φ ∧ ¬ (runF I (restrict I c v x)).HasEmpty := by
  have hr : IsResidualColoringOf I.G (restrict I c v x) φ := by
    refine ⟨fun w hw => ?_, hφ.2⟩
    by_cases h : w = v
    · subst h; simp [restrict, hv]
    · simp only [restrict, Function.update_of_ne h]; exact hφ.1 w hw
  exact sound_res I.G _ φ hr _ _ (runF_reach I _ (restrict_sub I c v x hc hx))

theorem trial_closed (h2 : MaxListLE 2 I) (hc : ∀ w, c.L w ⊆ I.L w) (hx : x ∈ c.L v) (hv : v ∈ c.S)
    (hE : ¬ (runF I (restrict I c v x)).HasEmpty) (φ : Fin I.n → ℕ)
    (hφ : IsResidualColoringOf I.G c φ) : IsResidualColoringOf I.G (runF I (restrict I c v x)) φ := by
  have hsub := restrict_sub I c v x hc hx
  have hreach := runF_reach I _ hsub
  have hT := runF_terminal I _ hsub
  obtain ⟨hS, hL, _⟩ := jr I.G _ _ _ hreach
  have h2le := two_le_card _ hT hE
  have key : ∀ w ∈ (runF I (restrict I c v x)).S, (runF I (restrict I c v x)).L w = c.L w := by
    intro w hw
    have hle := h2le w hw
    have hsw := (hL w).trans (restrict_sub_c I c v x hx w)
    have hc2 : (c.L w).card ≤ 2 := (Finset.card_le_card (hc w)).trans (h2 w)
    exact Finset.eq_of_subset_of_card_le hsw (by omega)
  refine ⟨fun w hw => by rw [key w hw]; exact hφ.1 w (hS hw), fun u hu w hw huw => hφ.2 u (hS hu) w (hS hw) huw⟩

end trial

theorem mem_two (h2 : MaxListLE 2 I) (c : PropState I.n) (hc : ∀ w, c.L w ⊆ I.L w) (v : Fin I.n)
    (hne : (c.L v).Nonempty) (z : ℕ) (hz : z ∈ c.L v) : z = (c.L v).min' hne ∨ z = (c.L v).max' hne := by
  by_contra hcon
  push_neg at hcon
  have hc2 : (c.L v).card ≤ 2 := (Finset.card_le_card (hc v)).trans (h2 v)
  have hlt : (c.L v).min' hne < z := lt_of_le_of_ne (Finset.min'_le _ _ hz) (Ne.symm hcon.1)
  have hlt2 : z < (c.L v).max' hne := lt_of_le_of_ne (Finset.le_max' _ _ hz) hcon.2
  have hsub : ({(c.L v).min' hne, z, (c.L v).max' hne} : Finset ℕ) ⊆ c.L v := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.min'_mem _ _
    · exact hz
    · exact Finset.max'_mem _ _
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_singleton] at this
  omega

theorem g2_good (h2 : MaxListLE 2 I) (c : PropState I.n) (hl : Live2 I c) (hg : Good2 I c) :
    Good2 I (g2 I c) := by
  have hne := live_ne I c hl
  have tr : ∀ x ∈ c.L (c.S.max' hl.2), Good2 I (runF I (restrict I c (c.S.max' hl.2) x)) := by
    intro x hx
    have hs := restrict_sub I c _ x hg.1 hx
    exact ⟨runF_sub I _ hs, fun _ => runF_terminal I _ hs⟩
  simp only [g2, dif_pos hl]
  split_ifs
  · exact tr _ (Finset.max'_mem _ _)
  · exact tr _ (Finset.min'_mem _ _)

theorem g2_col_aux (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c) (v : Fin I.n)
    (hvS : v ∈ c.S) (hne : (c.L v).Nonempty) :
    ResCol I c ↔ ResCol I (if (runF I (restrict I c v ((c.L v).min' hne))).HasEmpty then
      runF I (restrict I c v ((c.L v).max' hne)) else runF I (restrict I c v ((c.L v).min' hne))) := by
  have hamem := Finset.min'_mem _ hne
  have hbmem := Finset.max'_mem _ hne
  split_ifs with hE
  · constructor
    · rintro ⟨φ, hφ⟩
      rcases mem_two I h2 c hg.1 v hne (φ v) (hφ.1 v hvS) with h | h
      · exact absurd hE (trial_sound I c v _ hg.1 hamem φ hφ h).2
      · exact ⟨φ, (trial_sound I c v _ hg.1 hbmem φ hφ h).1⟩
    · exact trial_back I c v _ hg.1 hbmem
  · constructor
    · rintro ⟨φ, hφ⟩; exact ⟨φ, trial_closed I c v _ h2 hg.1 hamem hvS hE φ hφ⟩
    · exact trial_back I c v _ hg.1 hamem

theorem g2_col (h2 : MaxListLE 2 I) (c : PropState I.n) (hl : Live2 I c) (hg : Good2 I c) :
    ResCol I c ↔ ResCol I (g2 I c) := by
  simp only [g2, dif_pos hl]
  exact g2_col_aux I h2 c hg _ (Finset.max'_mem _ _) _

theorem trial_card (c : PropState I.n) (hg : Good2 I c) (v : Fin I.n) (hvS : v ∈ c.S) (x : ℕ)
    (hx : x ∈ c.L v) (hE' : ¬ (runF I (restrict I c v x)).HasEmpty) :
    (runF I (restrict I c v x)).S.card < c.S.card := by
  have hs := restrict_sub I c v x hg.1 hx
  have hreach := runF_reach I _ hs
  have hT := runF_terminal I _ hs
  obtain ⟨hS, hL, _⟩ := jr I.G _ _ _ hreach
  have hLv : (restrict I c v x).L v = {x} := by simp [restrict]
  have hvn : v ∉ (runF I (restrict I c v x)).S := by
    intro hv
    have h2' := two_le_card _ hT hE' _ hv
    have := Finset.card_le_card (hL v)
    rw [hLv, Finset.card_singleton] at this; omega
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hS, fun e => hvn (by rw [e]; exact hvS)⟩

theorem g2_card (c : PropState I.n) (hl : Live2 I c) (hg : Good2 I c)
    (hE : ¬ (g2 I c).HasEmpty) : (g2 I c).S.card < c.S.card := by
  simp only [g2, dif_pos hl] at hE ⊢
  split_ifs at hE ⊢
  · exact trial_card I c hg _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _) hE
  · exact trial_card I c hg _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _) hE

theorem final_col (c : PropState I.n) (hl : ¬ Live2 I c) : ResCol I c ↔ ¬ c.HasEmpty := by
  constructor
  · rintro ⟨φ, hφ⟩ ⟨w, hw, he⟩; have := hφ.1 w hw; rw [he] at this; simp at this
  · intro hE
    have hS : c.S = ∅ := by
      by_contra h; exact hl ⟨hE, Finset.nonempty_iff_ne_empty.mpr h⟩
    exact ⟨fun _ => 0, fun w hw => by rw [hS] at hw; simp at hw,
      fun u hu => by rw [hS] at hu; simp at hu⟩

theorem init_col : ResCol I (tfin I) ↔ ListColorable I := by
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨φ, hφ⟩ := extend I.G _ _ _ (tfin_reach I) ψ hψ
    exact ⟨φ, (res_init I.G I.L φ).mp hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (sound_res I.G _ φ ((res_init I.G I.L φ).mpr hφ) _ _ (tfin_reach I)).1⟩

theorem init_good : Good2 I (tfin I) := ⟨tfin_sub I, fun _ => tfin_terminal I⟩

end KColoringFaster.ListBootstrap.Norm


