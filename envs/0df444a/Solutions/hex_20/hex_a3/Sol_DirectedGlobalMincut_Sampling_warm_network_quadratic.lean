-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.warm_network_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:07.167134+00:00
-- url     : https://prove2.me/submissions/bdd6fc51-2853-4e30-b648-49d27c6639af

import Mathlib
import Theorems.hex_5e.hex_11.Thm_DirectedGlobalMincut_Sampling_warm_network_size

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace WLB

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TP (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) : Prop where
  sub : T ⊆ G.arcs
  noroot : ∀ a ∈ T, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (Rel G T) r v

lemma tp_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) : TP G r T := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  refine ⟨A.arcs_subset, A.root_inDeg, fun v hv' => A.inDeg_one v (by simp [hv]) hv', fun v => ?_⟩
  exact A.reach v (by simp [hv])

variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

lemma TP.eq_of_head (h : TP G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.uniq (G.head a) (h.noroot a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

lemma TP.not_cyc (h : TP G r T) (x : Fin n) : ¬ Relation.TransGen (Rel G T) x x := by
  have key : ∀ x, Relation.TransGen (Rel G T) x x →
      x ≠ r ∧ ∃ a ∈ T, G.head a = x ∧ Relation.TransGen (Rel G T) (G.tail a) (G.tail a) := by
    intro x hx
    obtain ⟨y, hxy, a, ha, hay, hax⟩ := Relation.TransGen.tail'_iff.1 hx
    refine ⟨fun hxr => h.noroot a ha (hax.trans hxr), a, ha, hax, ?_⟩
    rw [hay]
    exact Relation.TransGen.head' ⟨a, ha, hay, hax⟩ hxy
  have : ∀ u, Relation.ReflTransGen (Rel G T) r u → ¬ Relation.TransGen (Rel G T) u u := by
    intro u hu
    induction hu with
    | refl => intro hc; exact (key r hc).1 rfl
    | @tail s t _ hst ih =>
      obtain ⟨a, ha, has, hat⟩ := hst
      intro hc
      obtain ⟨_, b, hb, hbt, hcb⟩ := key t hc
      have : a = b := h.eq_of_head ha hb (hat.trans hbt.symm)
      subst this
      rw [has] at hcb
      exact ih hcb
  exact this x (h.reach x)

lemma TP.antisymm (h : TP G r T) {x y : Fin n} (hxy : Relation.ReflTransGen (Rel G T) x y)
    (hyx : Relation.ReflTransGen (Rel G T) y x) : x = y := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head hxy with h1 | ⟨c, hxc, hcy⟩
  · exact hne h1
  · exact h.not_cyc x (Relation.TransGen.head' hxc (hcy.trans hyx))

def Sub (G : Graph n m) (T : Finset (Fin m)) (c u : Fin n) : Prop :=
  Relation.ReflTransGen (Rel G T) c u

lemma TP.not_sub_root (h : TP G r T) {c : Fin n} (hc : c ≠ r) : ¬ Sub G T c r := by
  intro hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, _, a, ha, _, har⟩
  · exact hc h1.symm
  · exact h.noroot a ha har

lemma TP.sub_step_iff (h : TP G r T) {f e : Fin m} (hf : f ∈ T) (he : e ∈ T) (hne : e ≠ f) :
    Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e) := by
  constructor
  · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro hs
    rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
    · exact absurd (h.eq_of_head he hf h1) hne
    · have : a = e := h.eq_of_head ha he hae
      subst this
      rw [haz]; exact hz

lemma TP.ureach_sub (h : TP G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Sub G T (G.head f) u ↔ Sub G T (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := h.sub_step_iff hf heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih, ← h1, ← h2]; exact this
    · rw [ih, ← h1, ← h2]; exact this.symm

lemma TP.mem_path (h : TP G r T) {f e : Fin m} (hf : f ∈ T)
    (hsep : ¬ (Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e))) :
    f ∈ pathEdges G T e := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, fun hr => hsep (h.ureach_sub hf hr)⟩


def tl (k : ℕ) (e : Fin (2 * k)) : Fin (k + 1) :=
  ⟨if e.val < k then e.val else e.val - k + 1, by split_ifs <;> omega⟩
def hd (k : ℕ) (e : Fin (2 * k)) : Fin (k + 1) :=
  ⟨if e.val < k then e.val + 1 else 0, by split_ifs <;> omega⟩

def GG (k : ℕ) : DirectedGlobalMincut.Sampling.Graph (k + 1) (2 * k) := ⟨tl k, hd k, Finset.univ⟩

def TT (k : ℕ) : Finset (Fin (2 * k)) := Finset.univ.filter (fun e => e.val < k)

lemma tree_arc {k : ℕ} (i : ℕ) (hi : i < k) :
    (⟨i, by omega⟩ : Fin (2 * k)) ∈ TT k ∧ ((GG k).tail ⟨i, by omega⟩).val = i ∧
      ((GG k).head ⟨i, by omega⟩).val = i + 1 := by
  refine ⟨by simp [TT, hi], ?_, ?_⟩
  · simp [GG, tl, hi]
  · simp [GG, hd, hi]

lemma reach_up {k : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) :
    Relation.ReflTransGen (Rel (GG k) (TT k)) ⟨a, by omega⟩ ⟨b, by omega⟩ := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b hab ih =>
    obtain ⟨h1, h2, h3⟩ := tree_arc (k := k) b (by omega)
    exact (ih (by omega)).tail ⟨_, h1, Fin.ext h2, Fin.ext h3⟩

lemma isTree (k : ℕ) : IsTree (GG k) 0 (TT k) :=
  ⟨{ verts := Finset.univ, arcs := TT k, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := by
       intro a ha h
       have := congrArg Fin.val h
       simp only [TT, Finset.mem_filter, Finset.mem_univ, true_and] at ha
       simp [GG, hd, ha] at this
     inDeg_one := by
       intro v _ hv
       have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
       obtain ⟨h1, _, h3⟩ := tree_arc (k := k) (v.val - 1) (by omega)
       refine ⟨_, ⟨h1, Fin.ext (by rw [h3]; omega)⟩, ?_⟩
       rintro a ⟨ha, hav⟩
       simp only [TT, Finset.mem_filter, Finset.mem_univ, true_and] at ha
       have := congrArg Fin.val hav
       simp [GG, hd, ha] at this
       apply Fin.ext; simp; omega
     reach := by
       intro v _
       have := reach_up (k := k) 0 v.val (Nat.zero_le _) (by omega)
       exact this }, rfl, rfl, rfl⟩

lemma not_reach_zero {k : ℕ} {x : Fin (k + 1)} (hx : x ≠ 0) :
    ¬ Relation.ReflTransGen (Rel (GG k) (TT k)) x 0 := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with h1 | ⟨z, _, a, ha, _, haz⟩
  · exact hx h1.symm
  · simp only [TT, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have := congrArg Fin.val haz
    simp [GG, hd, ha] at this

lemma path_card (k : ℕ) (j : ℕ) (hj : j < k) :
    j + 1 ≤ (pathEdges (GG k) (TT k) ⟨k + j, by omega⟩).card := by
  have h := tp_of (isTree k)
  have hsub : Finset.Iic (⟨j, by omega⟩ : Fin (2 * k)) ⊆ pathEdges (GG k) (TT k) ⟨k + j, by omega⟩ := by
    intro f hf
    rw [Finset.mem_Iic, Fin.le_def] at hf
    simp only at hf
    have hfT : f ∈ TT k := by simp [TT]; omega
    apply h.mem_path hfT
    intro hiff
    have hhf : ((GG k).head f).val = f.val + 1 := by simp [GG, hd]; try omega
    have htl : ((GG k).tail ⟨k + j, by omega⟩).val = j + 1 := by simp [GG, tl]; try omega
    have hhd : (GG k).head ⟨k + j, by omega⟩ = 0 := by apply Fin.ext; simp [GG, hd]
    have h1 : Sub (GG k) (TT k) ((GG k).head f) ((GG k).tail ⟨k + j, by omega⟩) := by
      have := reach_up (k := k) (f.val + 1) (j + 1) (by omega) (by omega)
      have e1 : (GG k).head f = ⟨f.val + 1, by omega⟩ := Fin.ext hhf
      have e2 : (GG k).tail ⟨k + j, by omega⟩ = ⟨j + 1, by omega⟩ := Fin.ext htl
      rw [e1, e2]; exact this
    have h2 := hiff.1 h1
    rw [hhd] at h2
    exact not_reach_zero (x := (GG k).head f) (by intro h0; have := congrArg Fin.val h0; rw [hhf] at this; simp at this) h2
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  simpa using this

lemma gauss (k : ℕ) : 2 * ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem lower (k : ℕ) (q : Fin (2 * k) → ℝ) :
    ∃ (G : DirectedGlobalMincut.Sampling.Graph (k + 1) (2 * k)) (T : Finset (Fin (2 * k))),
      IsTree G 0 T ∧ (2 * k) * (k + 1) ≤ 4 * (warmNetwork G 0 T q).graph.arcs.card := by
  refine ⟨GG k, TT k, isTree k, ?_⟩
  rw [(warm_network_size (GG k) 0 (TT k) (isTree k) q).1]
  let emb : Fin k ↪ Fin (2 * k) := ⟨fun j => ⟨k + j.val, by omega⟩, fun a b hab => by
    simp only [Fin.mk.injEq] at hab; exact Fin.ext (by omega)⟩
  have h1 : ∑ j : Fin k, (pathEdges (GG k) (TT k) (emb j)).card ≤
      ∑ e ∈ (GG k).arcs, (pathEdges (GG k) (TT k) e).card := by
    calc ∑ j : Fin k, (pathEdges (GG k) (TT k) (emb j)).card
        = ∑ e ∈ Finset.univ.map emb, (pathEdges (GG k) (TT k) e).card := by rw [Finset.sum_map]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e _; exact Finset.mem_univ e
        · intro _ _ _; exact Nat.zero_le _
  have h2 : ∑ j ∈ Finset.range k, (j + 1) ≤ ∑ j : Fin k, (pathEdges (GG k) (TT k) (emb j)).card := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => j + 1)]
    apply Finset.sum_le_sum
    intro j _
    exact path_card k j.val j.2
  have h3 := gauss k
  nlinarith

end WLB

theorem solution (k : ℕ) (q : Fin (2 * k) → ℝ) :
    ∃ (G : DirectedGlobalMincut.Sampling.Graph (k + 1) (2 * k)) (T : Finset (Fin (2 * k))),
      IsTree G 0 T ∧ (2 * k) * (k + 1) ≤ 4 * (warmNetwork G 0 T q).graph.arcs.card :=
  WLB.lower k q
