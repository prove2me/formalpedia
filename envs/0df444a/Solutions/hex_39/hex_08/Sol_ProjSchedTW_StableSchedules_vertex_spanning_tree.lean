-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.vertex_spanning_tree
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:54:39.502395+00:00
-- url     : https://prove2.me/submissions/3a9d14c5-8698-4622-ba8f-6dc7a1ab2daa

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_a5.hex_d3.Def_ProjSchedTW_StableSchedules_Trees
set_option autoImplicit false
namespace ProjSchedTW.StableSchedules
open Filter Topology
open Classical

variable {n : ℕ} {K : Type}

def reachN {V : Type} (Adj : V → V → Prop) (r : V) : ℕ → V → Prop
  | 0, j => j = r
  | k + 1, j => reachN Adj r k j ∨ ∃ i, reachN Adj r k i ∧ Adj i j

lemma reachN_mono {V : Type} (Adj : V → V → Prop) (r : V) {k m : ℕ} (h : k ≤ m) {j : V}
    (hj : reachN Adj r k j) : reachN Adj r m j := by
  induction m, h using Nat.le_induction with
  | base => exact hj
  | succ m _ ih => exact Or.inl ih

lemma reachN_ex {V : Type} (Adj : V → V → Prop) (r : V) {j : V}
    (h : Relation.ReflTransGen Adj r j) : ∃ k, reachN Adj r k j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hbc⟩⟩

lemma bfs {V : Type} (Adj : V → V → Prop) (r : V) (hr : ∀ j, Relation.ReflTransGen Adj r j) :
    ∃ d : V → ℕ, ∀ j, j ≠ r → ∃ i, Adj i j ∧ d i < d j := by
  have hex : ∀ j, ∃ k, reachN Adj r k j := fun j => reachN_ex Adj r (hr j)
  refine ⟨fun j => Nat.find (hex j), fun j hj => ?_⟩
  have hs := Nat.find_spec (hex j)
  generalize hm : Nat.find (hex j) = m at hs
  cases m with
  | zero => exact absurd hs hj
  | succ m =>
    have hnot : ¬ reachN Adj r m j := by
      have := Nat.find_min (hex j) (m := m) (by omega)
      exact this
    rcases hs with h | ⟨i, hi, hadj⟩
    · exact absurd h hnot
    · refine ⟨i, hadj, ?_⟩
      have : Nat.find (hex i) ≤ m := Nat.find_min' (hex i) hi
      show Nat.find (hex i) < Nat.find (hex j)
      omega

lemma conn_of {m : ℕ} (EG : Finset (Fin (m + 2) × Fin (m + 2))) (d : Fin (m + 2) → ℕ)
    (par : Fin (m + 2) → Fin (m + 2))
    (h : ∀ j, j ≠ 0 → d (par j) < d j ∧ ((par j, j) ∈ EG ∨ (j, par j) ∈ EG)) :
    (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  induction' hd : d j using Nat.strong_induction_on with k ih generalizing j
  by_cases hj : j = 0
  · subst hj; exact SimpleGraph.Reachable.refl _
  · obtain ⟨hlt, hmem⟩ := h j hj
    have hr : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Reachable 0 (par j) :=
      ih (d (par j)) (by omega) (par j) rfl
    have hadj : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Adj (par j) j := by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, hmem⟩
      intro heq; rw [heq] at hlt; omega
    exact hr.trans hadj.reachable

lemma zero_of_conn {m : ℕ} (EG : Finset (Fin (m + 2) × Fin (m + 2)))
    (hc : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected) (x : Fin (m + 2) → ℝ)
    (hx0 : x 0 = 0) (hx : ∀ e ∈ EG, x e.2 - x e.1 = 0) : ∀ j, x j = 0 := by
  intro j
  have hr := hc.preconnected 0 j
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx0
  | tail _ hbc ih =>
    rename_i b c
    rw [SimpleGraph.fromRel_adj] at hbc
    rcases hbc.2 with h | h
    · have := hx _ h; simp only at this; linarith
    · have := hx _ h; simp only at this; linarith

lemma card_idx {m : ℕ} (e : Fin (m + 2) → Fin (m + 2) × Fin (m + 2))
    (hinj : Set.InjOn e {j | j ≠ 0}) :
    ((Finset.univ.filter (fun j : Fin (m + 2) => j ≠ 0)).image e).card = m + 1 := by
  rw [Finset.card_image_of_injOn (by simpa using hinj)]
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma ev_pos (a b : ℝ) (ha : 0 ≤ a) (h : a = 0 → 0 ≤ b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ a + t * b := by
  by_cases h0 : a = 0
  · have hb := h h0
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (0:ℝ) < t := ht
    rw [h0, zero_add]; exact mul_nonneg this.le hb
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hc : Continuous fun t : ℝ => a + t * b := by fun_prop
    have h1 : (0:ℝ) < a + 0 * b := by simpa using hpos
    have := (hc.tendsto 0).eventually (lt_mem_nhds h1)
    exact eventually_nhdsWithin_of_eventually_nhds (this.mono fun t ht => ht.le)


def Adj (P : Project n K) (S : Fin (n + 2) → ℝ) (a b : Fin (n + 2)) : Prop :=
  (a, b) ∈ P.E ∧ S b - S a = (P.δ a b : ℝ)

lemma walk_tight (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (a j : Fin (n + 2)) (w : ℤ) (h : WalkLength P a j w) :
    (w : ℝ) ≤ S j - S a ∧ (S j - S a = (w : ℝ) → Relation.ReflTransGen (Adj P S) a j) := by
  induction h with
  | refl => exact ⟨by simp, fun _ => Relation.ReflTransGen.refl⟩
  | @step j l w hw hE ih =>
    have h1 := hS.2.2 (j, l) hE
    simp only at h1
    refine ⟨by push_cast; linarith [ih.1], fun heq => ?_⟩
    have e1 : S j - S a = (w : ℝ) := by push_cast at heq; linarith [ih.1]
    have e2 : S l - S j = (P.δ j l : ℝ) := by push_cast at heq; linarith [ih.1]
    exact (ih.2 e1).tail ⟨hE, e2⟩

lemma zero_reach (P : Project n K) (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P) (i : Fin (n + 2)) (h0 : S i = 0) :
    Relation.ReflTransGen (Adj P S) 0 i := by
  obtain ⟨w, hw, hwl⟩ := hreach i
  obtain ⟨h1, h2⟩ := walk_tight P S hS 0 i w hwl
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  apply h2
  rw [h0, hS.1]; rw [h0, hS.1] at h1; linarith

lemma pert (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (x : Fin (n + 2) → ℝ) (hx0 : x 0 = 0)
    (hxt : ∀ a b, Adj P S a b → 0 ≤ x b - x a) (hxz : ∀ i, S i = 0 → 0 ≤ x i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (S + t • x) ∈ timeFeasibleSet P := by
  have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ S i + t * x i := by
    rw [Filter.eventually_all]
    intro i
    exact ev_pos _ _ (hS.2.1 i) (hxz i)
  have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e ∈ P.E,
      (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + t * x e.2) - (S e.1 + t * x e.1) := by
    rw [Filter.eventually_all_finset]
    intro e he
    have := ev_pos (S e.2 - S e.1 - P.δ e.1 e.2) (x e.2 - x e.1)
      (by linarith [hS.2.2 e he])
      (fun h => hxt e.1 e.2 ⟨he, by linarith⟩)
    filter_upwards [this] with t ht
    linarith
  filter_upwards [e1, e2] with t h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp [hS.1, hx0]
  · intro i; simpa using h1 i
  · intro e he; simpa using h2 e he

lemma finish (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (EG : Finset (Fin (n + 2) × Fin (n + 2)))
    (hc : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected)
    (ht : ∀ e ∈ EG, Adj P S e.1 e.2) :
    UniquelySolves P.δ EG S := by
  refine ⟨⟨hS.1, fun e he => (ht e he).2⟩, fun T hT => ?_⟩
  have := zero_of_conn EG hc (T - S) (by simp [hT.1, hS.1]) (fun e he => by
    simp only [Pi.sub_apply]
    have h1 := hT.2 e he
    have h2 := (ht e he).2
    linarith)
  funext j
  have := this j
  simp only [Pi.sub_apply] at this
  linarith

lemma tree_exists (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Adj P S a b ∨ Adj P S b a) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        EG ⊆ P.E ∧ IsSpanningTree EG ∧ UniquelySolves P.δ EG S := by
  obtain ⟨d, hd⟩ := bfs _ 0 hr
  choose! par hpar using hd
  let e : Fin (n + 2) → Fin (n + 2) × Fin (n + 2) :=
    fun j => if Adj P S (par j) j then (par j, j) else (j, par j)
  have he : ∀ j, j ≠ 0 → Adj P S (e j).1 (e j).2 := by
    intro j hj
    by_cases h : Adj P S (par j) j
    · simp only [e, if_pos h]; exact h
    · simp only [e, if_neg h]; exact ((hpar j hj).1).resolve_left h
  have hinj : Set.InjOn e {j | j ≠ 0} := by
    intro j hj j' hj' hee
    have h1 := (hpar j hj).2
    have h2 := (hpar j' hj').2
    simp only [e] at hee
    split_ifs at hee with c1 c2 c2 <;> simp only [Prod.mk.injEq] at hee
    · exact hee.2
    · have e1 := congrArg d hee.1
      have e2 := congrArg d hee.2
      omega
    · have e1 := congrArg d hee.1
      have e2 := congrArg d hee.2
      omega
    · exact hee.1
  have hmem : ∀ j, j ≠ 0 → e j ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e :=
    fun j hj => Finset.mem_image_of_mem _ (by simpa using hj)
  have hc := conn_of ((Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e) d par
    (fun j hj => ⟨(hpar j hj).2, by
      have := hmem j hj
      by_cases h : Adj P S (par j) j
      · left; simp only [e, if_pos h] at this; exact this
      · right; simp only [e, if_neg h] at this; exact this⟩)
  have ht : ∀ x ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e,
      Adj P S x.1 x.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact he j (by simpa using hj)
  exact ⟨_, fun x hx => (ht x hx).1, ⟨card_idx e hinj, hc⟩, finish P S hS _ hc ht⟩

lemma outtree_exists (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Adj P S a b) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        EG ⊆ P.E ∧ IsSpanningOuttree 0 EG ∧ UniquelySolves P.δ EG S := by
  obtain ⟨d, hd⟩ := bfs _ 0 hr
  choose! par hpar using hd
  let e : Fin (n + 2) → Fin (n + 2) × Fin (n + 2) := fun j => (par j, j)
  have hinj : Set.InjOn e {j | j ≠ 0} := by
    intro j hj j' hj' hee
    simp only [e, Prod.mk.injEq] at hee
    exact hee.2
  have hc := conn_of ((Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e) d par
    (fun j hj => ⟨(hpar j hj).2, Or.inl (Finset.mem_image_of_mem _ (by simpa using hj))⟩)
  have ht : ∀ x ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e,
      Adj P S x.1 x.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact (hpar j (by simpa using hj)).1
  refine ⟨_, fun x hx => (ht x hx).1, ⟨⟨card_idx e hinj, hc⟩, ?_⟩, finish P S hS _ hc ht⟩
  intro j
  induction' hd : d j using Nat.strong_induction_on with k ih generalizing j
  by_cases hj : j = 0
  · subst hj; exact Relation.ReflTransGen.refl
  · have h1 := ih (d (par j)) (by have := (hpar j hj).2; omega) (par j) rfl
    exact h1.tail (Finset.mem_image_of_mem _ (by simpa using hj))

lemma rtg_mono {V : Type} (r p : V → V → Prop) (a b : V) (h : ∀ x y, r x y → p x y)
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

lemma ext_reach (P : Project n K) (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ (timeFeasibleSet P).extremePoints ℝ) :
    ∀ j, Relation.ReflTransGen (fun a b => Adj P S a b ∨ Adj P S b a) 0 j := by
  have hS1 : S ∈ timeFeasibleSet P := hS.1
  set R := fun a b => Adj P S a b ∨ Adj P S b a with hR
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen R 0 i then 0 else 1
  have hx0 : x 0 = 0 := by simp only [x]; rw [if_pos Relation.ReflTransGen.refl]
  have hz : ∀ i, S i = 0 → x i = 0 := fun i hi => by
    have := zero_reach P hreach S hS1 i hi
    simp only [x]; rw [if_pos]
    exact rtg_mono _ _ 0 i (fun a b h => Or.inl h) this
  have hxe : ∀ a b, Adj P S a b → x b - x a = 0 := fun a b h => by
    by_cases ha : Relation.ReflTransGen R 0 a
    · have hb : Relation.ReflTransGen R 0 b := ha.tail (Or.inl h)
      simp [x, ha, hb]
    · have hb : ¬ Relation.ReflTransGen R 0 b := fun hb => ha (hb.tail (Or.inr h))
      simp [x, ha, hb]
  have h1 := pert P S hS1 x hx0 (fun a b h => (hxe a b h).ge) (fun i hi => (hz i hi).ge)
  have h2 := pert P S hS1 (-x) (by simp [hx0])
    (fun a b h => by have := hxe a b h; simp; linarith) (fun i hi => by simp [hz i hi])
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, htp⟩ := (h1.and (h2.and h3)).exists
  have key := hS.2 ht1 ht2 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
    funext i; simp; ring⟩
  intro j
  by_contra hj
  have := congrFun key j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, if_neg hj] at this
  linarith

lemma min_reach (P : Project n K) (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : Minimal (· ∈ timeFeasibleSet P) S) :
    ∀ j, Relation.ReflTransGen (fun a b => Adj P S a b) 0 j := by
  have hS1 : S ∈ timeFeasibleSet P := hS.1
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  set R := fun a b => Adj P S a b with hR
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen R 0 i then 0 else -1
  have hx0 : x 0 = 0 := by simp only [x]; rw [if_pos Relation.ReflTransGen.refl]
  have h1 := pert P S hS1 x hx0 (fun a b h => by
    by_cases ha : Relation.ReflTransGen R 0 a
    · have hb : Relation.ReflTransGen R 0 b := ha.tail h
      simp [x, ha, hb]
    · by_cases hb : Relation.ReflTransGen R 0 b
      · simp [x, ha, hb]
      · simp [x, ha, hb]) (fun i hi => by
    have := zero_reach P hreach S hS1 i hi
    have h' : Relation.ReflTransGen R 0 i := this
    simp only [x, if_pos h']; exact le_refl _)
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, htp⟩ := (h1.and h3).exists
  have hxle : ∀ i, x i ≤ 0 := fun i => by simp only [x]; split_ifs <;> norm_num
  have hle : S + t • x ≤ S := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hxle i]
  have := hS.2 ht1 hle j0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, if_neg hj0] at this
  linarith

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ (timeFeasibleSet P).extremePoints ℝ) :
    (∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ IsSpanningTree EG ∧
      UniquelySolves P.δ EG S) ∧
    (Minimal (· ∈ timeFeasibleSet P) S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ IsSpanningOuttree 0 EG ∧
        UniquelySolves P.δ EG S) :=
  ⟨tree_exists P S hS.1 (ext_reach P hreach S hS), fun hm =>
    outtree_exists P S hS.1 (min_reach P hreach S hm)⟩

end ProjSchedTW.StableSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ ProjSchedTW.StableSchedules.WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ (ProjSchedTW.StableSchedules.timeFeasibleSet P).extremePoints ℝ) :
    (∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧
      ProjSchedTW.StableSchedules.IsSpanningTree EG ∧
      ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) ∧
    (Minimal (· ∈ ProjSchedTW.StableSchedules.timeFeasibleSet P) S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧
        ProjSchedTW.StableSchedules.IsSpanningOuttree 0 EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) :=
  ProjSchedTW.StableSchedules.main P hreach S hS
