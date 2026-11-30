-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.integral_flow_cut_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:13.989278+00:00
-- url     : https://prove2.me/submissions/5acb7b04-dd4d-4513-9c2c-21421f27a299

import Theorems.hex_b0.hex_56.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_integral

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTIntArc

/-- greedy split of a pair demand R over the arc records, in list order -/
noncomputable def split : List Arc → (ℕ → ℕ → ℝ) → List ℝ
  | [], _ => []
  | e :: l, R =>
    min e.capacity (R e.tail e.head) ::
      split l (fun u v => if u = e.tail ∧ v = e.head then R u v - min e.capacity (R e.tail e.head)
        else R u v)

def pw (l : List Arc) (u v : ℕ) : ℝ :=
  (l.map fun e => if e.tail ∈ ({u} : Finset ℕ) ∧ e.head ∈ ({v} : Finset ℕ) then e.capacity else 0).sum

lemma split_spec (l : List Arc) (hc : ∀ e ∈ l, 0 ≤ e.capacity) (R : ℕ → ℕ → ℝ)
    (hR0 : ∀ u v, 0 ≤ R u v) (hR1 : ∀ u v, R u v ≤ pw l u v) :
    (split l R).length = l.length ∧
    (∀ p ∈ l.zip (split l R), 0 ≤ p.2 ∧ p.2 ≤ p.1.capacity) ∧
    (∀ u v, ((l.zip (split l R)).map fun p =>
      if p.1.tail = u ∧ p.1.head = v then p.2 else 0).sum = R u v) ∧
    ((∀ e ∈ l, ∃ n : ℤ, e.capacity = n) → (∀ u v, ∃ n : ℤ, R u v = n) →
      ∀ y ∈ split l R, ∃ n : ℤ, y = n) := by
  induction l generalizing R with
  | nil =>
    refine ⟨rfl, by simp, ?_, by simp [split]⟩
    intro u v
    have h1 := hR0 u v
    have h2 := hR1 u v
    simp [pw] at h2
    simp [split]
    linarith
  | cons e l ih =>
    set y := min e.capacity (R e.tail e.head) with hy
    set R' : ℕ → ℕ → ℝ := fun u v => if u = e.tail ∧ v = e.head then R u v - y else R u v with hR'
    have hce := hc e (List.mem_cons_self ..)
    have hy0 : 0 ≤ y := le_min hce (hR0 _ _)
    have hpw : ∀ u v, pw (e :: l) u v =
        (if e.tail = u ∧ e.head = v then e.capacity else 0) + pw l u v := by
      intro u v
      simp only [pw, List.map_cons, List.sum_cons, mem_singleton]
    have hR'0 : ∀ u v, 0 ≤ R' u v := by
      intro u v
      simp only [R']
      split_ifs with h
      · have : y ≤ R e.tail e.head := min_le_right _ _
        obtain ⟨rfl, rfl⟩ := h
        linarith
      · exact hR0 u v
    have hR'1 : ∀ u v, R' u v ≤ pw l u v := by
      intro u v
      have h := hR1 u v
      rw [hpw] at h
      simp only [R']
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [and_self, if_true] at h
        rcases le_total e.capacity (R e.tail e.head) with h2 | h2
        · rw [hy, min_eq_left h2]; linarith
        · rw [hy, min_eq_right h2]
          linarith [show (0 : ℝ) ≤ pw l e.tail e.head from by
            unfold pw; apply List.sum_nonneg; intro x hx; rw [List.mem_map] at hx
            obtain ⟨e', he', rfl⟩ := hx; split_ifs
            · exact hc e' (List.mem_cons_of_mem _ he')
            · exact le_refl 0]
      · have : ¬ (e.tail = u ∧ e.head = v) := fun h' => h1 ⟨h'.1.symm, h'.2.symm⟩
        rw [if_neg this] at h
        linarith
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (fun e' he' => hc e' (List.mem_cons_of_mem _ he')) R' hR'0 hR'1
    have hsplit : split (e :: l) R = y :: split l R' := rfl
    refine ⟨by rw [hsplit]; simp [ih1], ?_, ?_, ?_⟩
    · intro p hp
      rw [hsplit, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hy0, min_le_left _ _⟩
      · exact ih2 p hp
    · intro u v
      rw [hsplit, List.zip_cons_cons, List.map_cons, List.sum_cons, ih3 u v]
      simp only [R']
      by_cases h : e.tail = u ∧ e.head = v
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
        simp
    · intro hZ hRZ z hz
      rw [hsplit, List.mem_cons] at hz
      rcases hz with rfl | hz
      · obtain ⟨a, ha⟩ := hZ e (List.mem_cons_self ..)
        obtain ⟨b, hb⟩ := hRZ e.tail e.head
        rcases le_total e.capacity (R e.tail e.head) with h2 | h2
        · exact ⟨a, by rw [hy, min_eq_left h2, ha]⟩
        · exact ⟨b, by rw [hy, min_eq_right h2, hb]⟩
      · apply ih4 (fun e' he' => hZ e' (List.mem_cons_of_mem _ he')) _ z hz
        intro u v
        simp only [R']
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a, ha⟩ := hZ e (List.mem_cons_self ..)
          obtain ⟨b, hb⟩ := hRZ e.tail e.head
          rcases le_total e.capacity (R e.tail e.head) with h2 | h2
          · exact ⟨b - a, by rw [hy, min_eq_left h2, ha, hb]; push_cast; ring⟩
          · exact ⟨0, by rw [hy, min_eq_right h2]; simp⟩
        · exact hRZ u v

lemma fin_zip (F : Arc → ℝ → ℝ) : ∀ (l : List Arc) (ys : List ℝ), ys.length = l.length →
    (∑ i : Fin l.length, F (l.get i) (ys.getD i 0)) = ((l.zip ys).map fun p => F p.1 p.2).sum
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, y :: ys, h => by
    have h' : ys.length = l.length := by simpa using h
    show ∑ i : Fin (l.length + 1), F ((a :: l).get i) ((y :: ys).getD i 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    congr 1
    exact fin_zip F l ys h'

lemma map_sub_sum (L : List (Arc × ℝ)) (f g : Arc × ℝ → ℝ) :
    (L.map fun p => f p - g p).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma out_split (V : Finset ℕ) (v : ℕ) (L : List (Arc × ℝ)) (hL : ∀ p ∈ L, p.1.head ∈ V) :
    (L.map fun p => if p.1.tail = v then p.2 else 0).sum =
      V.sum fun w => (L.map fun p => if p.1.tail = v ∧ p.1.head = w then p.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
    congr 1
    have hp := hL p (List.mem_cons_self ..)
    by_cases h : p.1.tail = v
    · simp only [h, true_and, if_true]
      rw [sum_ite_eq, if_pos hp]
    · simp [h]

lemma in_split (V : Finset ℕ) (v : ℕ) (L : List (Arc × ℝ)) (hL : ∀ p ∈ L, p.1.tail ∈ V) :
    (L.map fun p => if p.1.head = v then p.2 else 0).sum =
      V.sum fun u => (L.map fun p => if p.1.tail = u ∧ p.1.head = v then p.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
    congr 1
    have hp := hL p (List.mem_cons_self ..)
    by_cases h : p.1.head = v
    · simp only [h, and_true, if_true]
      rw [sum_ite_eq, if_pos hp]
    · simp [h]

end CCTIntArc

open CCTIntArc in
theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) (hst : s ≠ t) :
    -- with integer capacities there is an integral arc-indexed maximum flow with a minimum cut
    ∃ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X ∧ OptimalPair G s t X ∧
      ∀ i, ∃ n : ℤ, flow i = n := by
  classical
  set V := G.vertices with hVdef
  obtain ⟨val, g, X, hgZ, hgb, hgc, hgv, hX, hcX, hmin⟩ :=
    Oracle.pair_max_flow_integral G hV hloop hZ s t hs ht hst
  have hcap : ∀ e ∈ G.arcs, 0 ≤ e.capacity := fun e he => (hV e he).2.2
  obtain ⟨hlen, hbd, hpair, hint⟩ := split_spec G.arcs hcap g (fun u v => (hgb u v).1)
    (fun u v => (hgb u v).2)
  set ys := split G.arcs g with hys
  let flow : ℕ → ℝ := fun i => ys.getD i 0
  have hmemz : ∀ p ∈ G.arcs.zip ys, p.1 ∈ G.arcs := fun p hp => List.of_mem_zip hp |>.1
  -- divergence as pair flows
  have hdiv : ∀ v, divergence G flow v =
      (V.sum fun w => g v w) - (V.sum fun u => g u v) := by
    intro v
    have := fin_zip (fun e y => (if e.tail = v then y else 0) - (if e.head = v then y else 0))
      G.arcs ys hlen
    rw [show divergence G flow v = ∑ i : Fin G.arcs.length,
      (fun e y => (if e.tail = v then y else 0) - (if e.head = v then y else 0) : Arc → ℝ → ℝ)
        (G.arcs.get i) (ys.getD i 0) from rfl]
    rw [this, map_sub_sum, out_split V v _ (fun p hp => (hV _ (hmemz p hp)).2.1),
      in_split V v _ (fun p hp => (hV _ (hmemz p hp)).1)]
    simp only [hpair]
  have hcons : ∀ v ∈ V, v ≠ s → v ≠ t → divergence G flow v = 0 := by
    intro v hv hvs hvt
    rw [hdiv]
    linarith [hgc v hv hvs hvt]
  have htot : (V.sum fun v => divergence G flow v) = 0 := by
    simp only [hdiv, sum_sub_distrib]
    rw [sum_comm]
    ring
  have hdivs : divergence G flow s = cut G X := by
    have h1 := add_sum_erase V (fun v => divergence G flow v) hs
    have h2 : ((V.erase s).sum fun v => divergence G flow v) = divergence G flow t := by
      rw [sum_eq_single t]
      · intro v hv hvt
        exact hcons v (mem_of_mem_erase hv) (ne_of_mem_erase hv) hvt
      · intro h; exact absurd (mem_erase.mpr ⟨hst.symm, ht⟩) h
    rw [hdiv t] at h2
    rw [hcX, ← hgv]
    linarith
  refine ⟨flow, X, ⟨hV, hs, ht, hst, hX, ?_, hcons, hdivs⟩, ⟨hX, hcX ▸ hmin⟩, ?_⟩
  · intro i hi
    have hi' : i < ys.length := hlen ▸ hi
    have hiz : i < (G.arcs.zip ys).length := by simp [hlen, hi]
    have hp := hbd _ (List.getElem_mem hiz)
    simp only [List.getElem_zip] at hp
    have e1 : flow i = ys[i] := by show ys.getD i 0 = ys[i]; exact List.getD_eq_getElem _ _ hi'
    have e2 : G.arcs[i]! = G.arcs[i] := by
      simp only [getElem!_def, List.getElem?_eq_getElem hi]
    rw [e1, e2]
    exact hp
  · intro i
    by_cases hi : i < ys.length
    · have e1 : flow i = ys[i] := by show ys.getD i 0 = ys[i]; exact List.getD_eq_getElem _ _ hi
      rw [e1]
      exact hint hZ (fun u v => hgZ u v) _ (List.getElem_mem hi)
    · have e1 : flow i = 0 := by
        show ys.getD i 0 = 0; exact List.getD_eq_default _ _ (not_lt.mp hi)
      exact ⟨0, by rw [e1]; simp⟩
