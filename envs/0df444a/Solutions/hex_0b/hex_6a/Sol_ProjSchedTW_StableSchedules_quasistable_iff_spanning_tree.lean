-- Prove2me | solution 1 for ProjSchedTW.StableSchedules.quasistable_iff_spanning_tree
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:52:15.806731+00:00
-- url     : https://prove2.me/submissions/e2068939-ebbf-49a5-9f28-294acd7a107a

import Mathlib
import Definitions.hex_1a.hex_9b.Def_ProjSchedTW_StableSchedules_Project
import Definitions.hex_e6.hex_6d.Def_ProjSchedTW_StableSchedules_Shifts
import Definitions.hex_a5.hex_d3.Def_ProjSchedTW_StableSchedules_Trees
set_option autoImplicit false
namespace ProjSchedTW.StableSchedules
open Filter Topology
open Classical

lemma res_of_order {n : ℕ} {K : Type} (P : Project n K) (T X : Fin (n + 2) → ℝ)
    (hT : T ∈ feasibleSet P) (hX : X ∈ timeFeasibleSet P)
    (h : scheduleOrder P T ⊆ scheduleOrder P X) : X ∈ feasibleSet P := by
  refine ⟨hX, hX.1, hX.2.1, ?_⟩
  intro k t ht
  unfold usage
  by_cases hA : (activeSet P X t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P X t) T hA
    have sub : activeSet P X t ⊆ activeSet P T (T m) := by
      intro i hi
      have hi' := hi
      have hm' := hm
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm' ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him
        have : (0:ℝ) < P.p i := by linarith [hi'.1, hi'.2]
        linarith
      · by_contra hc
        push Not at hc
        have : (i, m) ∈ scheduleOrder P T := ⟨him, hc⟩
        have h2 := (h this).2
        simp only at h2
        linarith [hi'.2, hm'.1]
    calc ∑ i ∈ activeSet P X t, P.r i k ≤ ∑ i ∈ activeSet P T (T m), P.r i k :=
          Finset.sum_le_sum_of_subset sub
      _ ≤ P.R k := hT.2.2.2 k (T m) (hT.2.2.1 m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA]; simp

lemma pp_shift {n : ℕ} {K : Type} (P : Project n K) (S X : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (hX : X ∈ orderPolytope P (scheduleOrder P S)) :
    X ∈ feasibleSet P ∧ scheduleOrder P S ⊆ scheduleOrder P X := by
  have hsub : scheduleOrder P S ⊆ scheduleOrder P X := fun e he => ⟨he.1, hX.2 e he⟩
  exact ⟨res_of_order P S X hS hX.1 hsub, hsub⟩


variable {n : ℕ} {K : Type}

def Adjd (P : Project n K) (S : Fin (n + 2) → ℝ) (a b : Fin (n + 2)) : Prop :=
  (a, b) ∈ orderArcs P (scheduleOrder P S) ∧
    S b - S a = ((orderWeight P (scheduleOrder P S) a b : ℤ) : ℝ)

lemma w_ge_delta (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    (e : Fin (n + 2) × Fin (n + 2)) (he : e ∈ P.E) :
    (P.δ e.1 e.2 : ℝ) ≤ ((orderWeight P O e.1 e.2 : ℤ) : ℝ) := by
  have : P.δ e.1 e.2 ≤ orderWeight P O e.1 e.2 := by
    unfold orderWeight
    by_cases h1 : (e.1, e.2) ∈ O
    · rw [if_pos h1, if_pos he]; exact le_max_left _ _
    · rw [if_neg h1]
  exact_mod_cast this

lemma w_ge_p (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    (e : Fin (n + 2) × Fin (n + 2)) (he : e ∈ O) :
    (P.p e.1 : ℝ) ≤ ((orderWeight P O e.1 e.2 : ℤ) : ℝ) := by
  have : (P.p e.1 : ℤ) ≤ orderWeight P O e.1 e.2 := by
    unfold orderWeight
    rw [if_pos he]
    by_cases h2 : (e.1, e.2) ∈ P.E
    · rw [if_pos h2]; exact le_max_right _ _
    · rw [if_neg h2]
  exact_mod_cast this

lemma w_le_of (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) (X : Fin (n + 2) → ℝ)
    (hX : X ∈ orderPolytope P O) (e : Fin (n + 2) × Fin (n + 2)) (he : e ∈ orderArcs P O) :
    ((orderWeight P O e.1 e.2 : ℤ) : ℝ) ≤ X e.2 - X e.1 := by
  have hE : e ∈ P.E → (P.δ e.1 e.2 : ℝ) ≤ X e.2 - X e.1 := fun h => hX.1.2.2 e h
  have hO : e ∈ O → (P.p e.1 : ℝ) ≤ X e.2 - X e.1 := fun h => by linarith [hX.2 e h]
  unfold orderWeight
  by_cases h1 : (e.1, e.2) ∈ O
  · rw [if_pos h1]
    by_cases h2 : (e.1, e.2) ∈ P.E
    · rw [if_pos h2]; push_cast; exact max_le (hE h2) (hO h1)
    · rw [if_neg h2]; exact_mod_cast hO h1
  · rw [if_neg h1]
    exact hE (he.resolve_right h1)

lemma zero_tight (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (i : Fin (n + 2)) (hi : i ≠ 0) (h0 : S i = 0) : Adjd P S 0 i := by
  have hmem : ((0 : Fin (n + 2)), i) ∈ scheduleOrder P S := by
    refine ⟨Ne.symm hi, ?_⟩
    show S 0 + (P.p 0 : ℝ) ≤ S i
    rw [P.p_zero, hS.1.1, h0]; simp
  refine ⟨Or.inr hmem, ?_⟩
  have hw : orderWeight P (scheduleOrder P S) 0 i = 0 := by
    unfold orderWeight
    rw [if_pos hmem]
    by_cases hE : ((0 : Fin (n + 2)), i) ∈ P.E
    · rw [if_pos hE, P.p_zero]
      have h1 := hS.1.2.2 (0, i) hE
      have h2 : (P.δ 0 i : ℝ) ≤ 0 := by
        have : S i - S 0 = 0 := by rw [hS.1.1, h0]; simp
        simpa [this] using h1
      have h3 : P.δ 0 i ≤ 0 := by exact_mod_cast h2
      simp [h3]
    · rw [if_neg hE, P.p_zero]; simp
  rw [hw]; simp [hS.1.1, h0]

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

lemma pert (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (x : Fin (n + 2) → ℝ) (hx0 : x 0 = 0)
    (hxt : ∀ a b, Adjd P S a b → 0 ≤ x b - x a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (S + t • x) ∈ orderPolytope P (scheduleOrder P S) := by
  have hSp : S ∈ orderPolytope P (scheduleOrder P S) := ⟨hS.1, fun e he => he.2⟩
  have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ S i + t * x i := by
    rw [Filter.eventually_all]
    intro i
    refine ev_pos _ _ (hS.1.2.1 i) (fun h0 => ?_)
    by_cases hi : i = 0
    · subst hi; rw [hx0]
    · have h3 := hxt 0 i (zero_tight P S hS i hi h0)
      rw [hx0] at h3; linarith
  have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e ∈ P.E,
      (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + t * x e.2) - (S e.1 + t * x e.1) := by
    rw [Filter.eventually_all_finset]
    intro e he
    have hd := w_ge_delta P (scheduleOrder P S) e he
    have hl := w_le_of P _ S hSp e (Or.inl he)
    have := ev_pos (S e.2 - S e.1 - P.δ e.1 e.2) (x e.2 - x e.1)
      (by linarith [hS.1.2.2 e he])
      (fun h => hxt e.1 e.2 ⟨Or.inl he, by linarith⟩)
    filter_upwards [this] with t ht
    linarith
  have e3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e ∈ scheduleOrder P S,
      (S e.1 + t * x e.1) + (P.p e.1 : ℝ) ≤ (S e.2 + t * x e.2) := by
    rw [Filter.eventually_all_finite (Set.toFinite _)]
    intro e he
    have hd := w_ge_p P (scheduleOrder P S) e he
    have hl := w_le_of P _ S hSp e (Or.inr he)
    have := ev_pos (S e.2 - (S e.1 + P.p e.1)) (x e.2 - x e.1)
      (by linarith [he.2])
      (fun h => hxt e.1 e.2 ⟨Or.inr he, by linarith⟩)
    filter_upwards [this] with t ht
    linarith
  filter_upwards [e1, e2, e3] with t h1 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hS.1.1, hx0]
  · intro i; simpa using h1 i
  · intro e he; simpa using h2 e he
  · intro e he; simpa using h3 e he

lemma qss_rigid (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : IsQuasistable P S)
    (x : Fin (n + 2) → ℝ) (hx0 : x 0 = 0)
    (hxt : ∀ a b, Adjd P S a b → x b - x a = 0) : x = 0 := by
  by_contra hne
  have h1 := pert P S hS.1 x hx0 (fun a b h => (hxt a b h).ge)
  have h2 := pert P S hS.1 (-x) (by simp [hx0])
    (fun a b h => by have := hxt a b h; simp; linarith)
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, htp⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨hf1, hO1⟩ := pp_shift P S _ hS.1 ht1
  obtain ⟨hf2, hO2⟩ := pp_shift P S _ hS.1 ht2
  have hne1 : S + t • x ≠ S := by
    intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have h5 : t * x i = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 htp.ne'
    · simpa using h6
  have hne2 : S + t • (-x) ≠ S := by
    intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this
    have h5 : t * x i = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 htp.ne'
    · simpa using h6
  refine hS.2 ⟨S + t • x, S + t • (-x), ⟨⟨hS.1, hf1, hne1⟩, hO1⟩, ⟨⟨hS.1, hf2, hne2⟩, hO2⟩,
    hne1, hne2, -1, by norm_num, ?_⟩
  funext i; simp

lemma tree_to_qss (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (EG : Finset (Fin (n + 2) × Fin (n + 2)))
    (hsub : ∀ e ∈ EG, e ∈ orderArcs P (scheduleOrder P S))
    (hu : UniquelySolves (orderWeight P (scheduleOrder P S)) EG S) : IsQuasistable P S := by
  refine ⟨hS, ?_⟩
  rintro ⟨S', S'', h1, h2, h3⟩
  obtain ⟨_, _, lam, hl, hS''⟩ := h3
  have hp1 : S' ∈ orderPolytope P (scheduleOrder P S) := ⟨h1.1.2.1.1, fun e he => (h1.2 he).2⟩
  have hp2 : S'' ∈ orderPolytope P (scheduleOrder P S) := ⟨h2.1.2.1.1, fun e he => (h2.2 he).2⟩
  have hz : ∀ e ∈ EG, S' e.2 - S' e.1 = S e.2 - S e.1 := by
    intro e he
    have a1 := w_le_of P _ S' hp1 e (hsub e he)
    have a2 := w_le_of P _ S'' hp2 e (hsub e he)
    have a3 := hu.1.2 e he
    have a4 := congrFun hS'' e.2
    have a5 := congrFun hS'' e.1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a4 a5
    have : lam * ((S' e.2 - S e.2) - (S' e.1 - S e.1)) ≥ 0 := by nlinarith
    have h7 : (S' e.2 - S e.2) - (S' e.1 - S e.1) ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  apply h1.1.2.2
  exact hu.2 S' ⟨h1.1.2.1.1.1, fun e he => by rw [hz e he]; exact hu.1.2 e he⟩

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

lemma finish (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (EG : Finset (Fin (n + 2) × Fin (n + 2)))
    (hc : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected)
    (ht : ∀ e ∈ EG, Adjd P S e.1 e.2) :
    UniquelySolves (orderWeight P (scheduleOrder P S)) EG S := by
  refine ⟨⟨hS.1.1, fun e he => (ht e he).2⟩, fun T hT => ?_⟩
  have := zero_of_conn EG hc (T - S) (by simp [hT.1, hS.1.1]) (fun e he => by
    simp only [Pi.sub_apply]
    have h1 := hT.2 e he
    have h2 := (ht e he).2
    linarith)
  funext j
  have := this j
  simp only [Pi.sub_apply] at this
  linarith

lemma card_idx {m : ℕ} (e : Fin (m + 2) → Fin (m + 2) × Fin (m + 2))
    (hinj : Set.InjOn e {j | j ≠ 0}) :
    ((Finset.univ.filter (fun j : Fin (m + 2) => j ≠ 0)).image e).card = m + 1 := by
  rw [Finset.card_image_of_injOn (by simpa using hinj)]
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma tree_exists (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Adjd P S a b ∨ Adjd P S b a) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ orderArcs P (scheduleOrder P S)) ∧ IsSpanningTree EG ∧
        UniquelySolves (orderWeight P (scheduleOrder P S)) EG S := by
  obtain ⟨d, hd⟩ := bfs _ 0 hr
  choose! par hpar using hd
  let e : Fin (n + 2) → Fin (n + 2) × Fin (n + 2) :=
    fun j => if Adjd P S (par j) j then (par j, j) else (j, par j)
  have he : ∀ j, j ≠ 0 → Adjd P S (e j).1 (e j).2 := by
    intro j hj
    by_cases h : Adjd P S (par j) j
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
      by_cases h : Adjd P S (par j) j
      · left; simp only [e, if_pos h] at this; exact this
      · right; simp only [e, if_neg h] at this; exact this⟩)
  have ht : ∀ x ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e,
      Adjd P S x.1 x.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact he j (by simpa using hj)
  exact ⟨_, fun x hx => (ht x hx).1, ⟨card_idx e hinj, hc⟩, finish P S hS _ hc ht⟩

lemma outtree_exists (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Adjd P S a b) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ orderArcs P (scheduleOrder P S)) ∧ IsSpanningOuttree 0 EG ∧
        UniquelySolves (orderWeight P (scheduleOrder P S)) EG S := by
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
      Adjd P S x.1 x.2 := by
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

lemma qss_reach (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : IsQuasistable P S) :
    ∀ j, Relation.ReflTransGen (fun a b => Adjd P S a b ∨ Adjd P S b a) 0 j := by
  set R := fun a b => Adjd P S a b ∨ Adjd P S b a with hR
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen R 0 i then 0 else 1
  have := qss_rigid P S hS x (by simp only [x]; rw [if_pos Relation.ReflTransGen.refl]) (fun a b h => by
    by_cases ha : Relation.ReflTransGen R 0 a
    · have hb : Relation.ReflTransGen R 0 b := ha.tail (Or.inl h)
      simp [x, ha, hb]
    · have hb : ¬ Relation.ReflTransGen R 0 b := fun hb => ha (hb.tail (Or.inr h))
      simp [x, ha, hb])
  intro j
  by_contra hj
  have := congrFun this j
  simp [x, hj] at this

lemma qas_reach (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : IsQuasiactive P S) :
    ∀ j, Relation.ReflTransGen (fun a b => Adjd P S a b) 0 j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  set R := fun a b => Adjd P S a b with hR
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen R 0 i then 0 else -1
  have h1 := pert P S hS.1 x (by simp only [x]; rw [if_pos Relation.ReflTransGen.refl]) (fun a b h => by
    by_cases ha : Relation.ReflTransGen R 0 a
    · have hb : Relation.ReflTransGen R 0 b := ha.tail h
      simp [x, ha, hb]
    · by_cases hb : Relation.ReflTransGen R 0 b
      · simp [x, ha, hb]
      · simp [x, ha, hb])
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, htp⟩ := (h1.and h3).exists
  obtain ⟨hf1, hO1⟩ := pp_shift P S _ hS.1 ht1
  have hxle : ∀ i, x i ≤ 0 := fun i => by simp only [x]; split_ifs <;> norm_num
  have hne1 : S + t • x ≠ S := by
    intro h
    have := congrFun h j0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, if_neg hj0] at this
    linarith
  exact hS.2 ⟨S + t • x, ⟨⟨hS.1, hf1, hne1⟩, hO1⟩, fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hxle i], hne1⟩

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ feasibleSet P) :
    (IsQuasistable P S ↔
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ orderArcs P (scheduleOrder P S)) ∧ IsSpanningTree EG ∧
        UniquelySolves (orderWeight P (scheduleOrder P S)) EG S) ∧
    (IsQuasiactive P S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ orderArcs P (scheduleOrder P S)) ∧ IsSpanningOuttree 0 EG ∧
        UniquelySolves (orderWeight P (scheduleOrder P S)) EG S) := by
  refine ⟨⟨fun hq => tree_exists P S hS (qss_reach P S hq), ?_⟩, fun hq => ?_⟩
  · rintro ⟨EG, h1, _, h3⟩
    exact tree_to_qss P S hS EG h1 h3
  · exact outtree_exists P S hS (qas_reach P S hq)

end ProjSchedTW.StableSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.StableSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ ProjSchedTW.StableSchedules.feasibleSet P) :
    (ProjSchedTW.StableSchedules.IsQuasistable P S ↔
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ ProjSchedTW.StableSchedules.orderArcs P
          (ProjSchedTW.StableSchedules.scheduleOrder P S)) ∧
        ProjSchedTW.StableSchedules.IsSpanningTree EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves (ProjSchedTW.StableSchedules.orderWeight P
          (ProjSchedTW.StableSchedules.scheduleOrder P S)) EG S) ∧
    (ProjSchedTW.StableSchedules.IsQuasiactive P S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        (∀ e ∈ EG, e ∈ ProjSchedTW.StableSchedules.orderArcs P
          (ProjSchedTW.StableSchedules.scheduleOrder P S)) ∧
        ProjSchedTW.StableSchedules.IsSpanningOuttree 0 EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves (ProjSchedTW.StableSchedules.orderWeight P
          (ProjSchedTW.StableSchedules.scheduleOrder P S)) EG S) :=
  ProjSchedTW.StableSchedules.main P S hS
