-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.acte_to_traversal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:02:31.661151+00:00
-- url     : https://prove2.me/submissions/f66bff65-b73c-43f3-b96b-0094cfadc7c7

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration

namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async.LB
open Classical
variable (h : List Update)
def ul (t : ℕ) : List ℕ := (h.getD t ([], 0)).1
def uc (t : ℕ) : ℕ := (h.getD t ([], 0)).2
lemma take_succ_eq (t : ℕ) (ht : t < h.length) :
    h.take (t+1) = h.take t ++ [(ul h t, uc h t)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp [ul, uc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
lemma layer_succ (t : ℕ) (ht : t < h.length) :
    layer (h.take (t+1)) = applyUpdate (layer (h.take t)) (ul h t, uc h t) := by
  rw [take_succ_eq h t ht, layer, List.foldl_append]; rfl
lemma wf_step (hw : WellFormed h) (t : ℕ) (ht : t < h.length) :
    ul h t ∈ layer (h.take t) ∧ (layer (h.take (t+1))).Nonempty := by
  have := hw (h.take t) (ul h t, uc h t) (by rw [← take_succ_eq h t ht]; exact List.take_prefix _ _)
  rw [take_succ_eq h t ht]; exact this
lemma mem_applyUpdate (L : Finset (List ℕ)) (ℓ : List ℕ) (c : ℕ) (v : List ℕ) :
    v ∈ applyUpdate L (ℓ, c) ↔ (v ≠ ℓ ∧ v ∈ L) ∨ ∃ i < c, v = ℓ ++ [i] := by
  simp only [applyUpdate, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (h1 | ⟨i, hi, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (h1 | ⟨i, hi, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨i, hi, rfl⟩
def NN (s : ℕ) (v : List ℕ) : Prop := v = [] ∨ ∃ t < s, ∃ i < uc h t, v = ul h t ++ [i]
def RM (s : ℕ) (v : List ℕ) : Prop := ∃ t < s, v = ul h t
lemma NN_succ (s : ℕ) (v : List ℕ) :
    NN h (s+1) v ↔ NN h s v ∨ ∃ i < uc h s, v = ul h s ++ [i] := by
  unfold NN
  constructor
  · rintro (h1 | ⟨t, ht, i, hi, rfl⟩)
    · exact Or.inl (Or.inl h1)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl (Or.inr ⟨t, ht, i, hi, rfl⟩)
      · exact Or.inr ⟨i, hi, rfl⟩
  · rintro ((h1 | ⟨t, ht, i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨t, by omega, i, hi, rfl⟩
    · exact Or.inr ⟨s, by omega, i, hi, rfl⟩
lemma RM_succ (s : ℕ) (v : List ℕ) : RM h (s+1) v ↔ RM h s v ∨ v = ul h s := by
  unfold RM
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact ⟨t, by omega, rfl⟩
    · exact ⟨s, by omega, rfl⟩
lemma NN_mono {s s' : ℕ} (hs : s ≤ s') {v : List ℕ} (hv : NN h s v) : NN h s' v := by
  rcases hv with h1 | ⟨t, ht, i, hi, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨t, by omega, i, hi, rfl⟩
lemma RM_mono {s s' : ℕ} (hs : s ≤ s') {v : List ℕ} (hv : RM h s v) : RM h s' v := by
  rcases hv with ⟨t, ht, rfl⟩
  exact ⟨t, by omega, rfl⟩
structure Inv (s : ℕ) : Prop where
  lay : ∀ v, v ∈ layer (h.take s) ↔ NN h s v ∧ ¬ RM h s v
  rmN : ∀ v, RM h s v → NN h s v
  pre : ∀ v, NN h s v → ∀ w, w <+: v → w ≠ v → RM h s w
lemma concat_dropLast (l : List ℕ) (i : ℕ) : (l ++ [i]).dropLast = l := List.dropLast_concat
lemma inv_all (hw : WellFormed h) : ∀ s ≤ h.length, Inv h s := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun v => ?_, fun v hv => ?_, fun v hv w hwv hne => ?_⟩
    · simp [layer, NN, RM]
    · obtain ⟨t, ht, _⟩ := hv; omega
    · rcases hv with rfl | ⟨t, ht, _⟩
      · exact absurd (List.prefix_nil.mp hwv) hne
      · omega
  | succ s ih =>
    intro hs
    have I := ih (by omega)
    have hlt : s < h.length := by omega
    obtain ⟨hℓ, -⟩ := wf_step h hw s hlt
    have hℓ' := (I.lay _).mp hℓ
    have fresh : ∀ i, ¬ NN h s (ul h s ++ [i]) := by
      intro i hn
      rcases hn with h1 | ⟨t, ht, j, hj, he⟩
      · simp at h1
      · have := congrArg List.dropLast he
        rw [concat_dropLast, concat_dropLast] at this
        exact hℓ'.2 ⟨t, ht, this⟩
    refine ⟨fun v => ?_, fun v hv => ?_, fun v hv w hwv hne => ?_⟩
    · rw [layer_succ h s hlt, mem_applyUpdate, I.lay, NN_succ, RM_succ]
      constructor
      · rintro (⟨hne, hN, hR⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨Or.inl hN, by rintro (h1 | h1) <;> [exact hR h1; exact hne h1]⟩
        · refine ⟨Or.inr ⟨i, hi, rfl⟩, ?_⟩
          rintro (h1 | h1)
          · exact fresh i (I.rmN _ h1)
          · have := congrArg List.length h1; simp at this
      · rintro ⟨(hN | ⟨i, hi, rfl⟩), hR⟩
        · exact Or.inl ⟨fun h1 => hR (Or.inr h1), hN, fun h1 => hR (Or.inl h1)⟩
        · exact Or.inr ⟨i, hi, rfl⟩
    · rw [RM_succ] at hv
      rcases hv with hv | rfl
      · exact NN_mono h (by omega) (I.rmN _ hv)
      · exact NN_mono h (by omega) hℓ'.1
    · rw [NN_succ] at hv
      rcases hv with hv | ⟨i, hi, rfl⟩
      · exact RM_mono h (by omega) (I.pre v hv w hwv hne)
      · rcases List.prefix_concat_iff.mp hwv with h1 | h1
        · exact absurd h1 hne
        · by_cases hw2 : w = ul h s
          · exact (RM_succ h s w).mpr (Or.inr hw2)
          · exact RM_mono h (by omega) (I.pre _ hℓ'.1 w h1 hw2)
lemma mem_treeNodes (hw : WellFormed h) (s : ℕ) (hs : s ≤ h.length) (v : List ℕ) :
    v ∈ treeNodes (h.take s) ↔ NN h s v := by
  have hlen : (h.take s).length = s := by simp; omega
  simp only [treeNodes, ancestors, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset,
    List.mem_inits, hlen]
  constructor
  · rintro ⟨t, ht, w, hw', hvw⟩
    rw [List.take_take, min_eq_left (by omega)] at hw'
    have I := inv_all h hw t (by omega)
    have hN := ((I.lay w).mp hw').1
    by_cases he : v = w
    · subst he; exact NN_mono h (by omega) hN
    · exact NN_mono h (by omega) (I.rmN _ (I.pre w hN v hvw he))
  · rintro (rfl | ⟨t, ht, i, hi, rfl⟩)
    · exact ⟨0, by omega, [], by simp [layer], List.prefix_refl _⟩
    · refine ⟨t+1, by omega, ul h t ++ [i], ?_, List.prefix_refl _⟩
      rw [List.take_take, min_eq_left (by omega)]
      have I := inv_all h hw (t+1) (by omega)
      rw [I.lay, NN_succ, RM_succ]
      have I0 := inv_all h hw t (by omega)
      refine ⟨Or.inr ⟨i, hi, rfl⟩, ?_⟩
      rintro (h1 | h1)
      · obtain ⟨hℓ, -⟩ := wf_step h hw t (by omega)
        have hℓ' := (I0.lay _).mp hℓ
        rcases I0.rmN _ h1 with h2 | ⟨t', ht', j, hj, he⟩
        · simp at h2
        · have := congrArg List.dropLast he
          rw [concat_dropLast, concat_dropLast] at this
          exact hℓ'.2 ⟨t', ht', this⟩
      · have := congrArg List.length h1; simp at this
lemma children_stable (hw : WellFormed h) {s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ h.length)
    (u : List ℕ) (hu : RM h s u) (i : ℕ) : NN h s' (u ++ [i]) ↔ NN h s (u ++ [i]) := by
  constructor
  · intro hn
    rcases hn with h1 | ⟨t, ht, j, hj, he⟩
    · simp at h1
    · have he2 := congrArg List.dropLast he
      rw [concat_dropLast, concat_dropLast] at he2
      have hij : i = j := by
        have := congrArg List.getLast? he; simpa using this
      subst hij
      by_cases hts : t < s
      · exact Or.inr ⟨t, hts, i, hj, by rw [he2]⟩
      · exfalso
        obtain ⟨hℓ, -⟩ := wf_step h hw t (by omega)
        have I := inv_all h hw t (by omega)
        have := ((I.lay _).mp hℓ).2
        apply this
        rw [← he2]
        exact RM_mono h (by omega) hu
  · exact NN_mono h hss
lemma layer_iff (hw : WellFormed h) {s : ℕ} (hs : s ≤ h.length) (v : List ℕ) :
    v ∈ layer (h.take s) ↔ NN h s v ∧ ¬ RM h s v := (inv_all h hw s hs).lay v
lemma persist (hw : WellFormed h) {j H : ℕ} (hj : j ≤ H) (hH : H ≤ h.length) (u : List ℕ)
    (hu : NN h j u) (huH : u ∈ layer (h.take H)) : u ∈ layer (h.take j) := by
  rw [layer_iff h hw hH] at huH
  rw [layer_iff h hw (by omega)]
  exact ⟨hu, fun hr => huH.2 (RM_mono h hj hr)⟩
lemma proper_prefix_not_layer (hw : WellFormed h) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ h.length)
    (v : List ℕ) (hv : NN h j v) (w : List ℕ) (hwv : w <+: v) (hne : w ≠ v) :
    w ∉ layer (h.take j') := by
  rw [layer_iff h hw hj']
  intro ⟨_, h2⟩
  exact h2 (RM_mono h hj ((inv_all h hw j (by omega)).pre v hv w hwv hne))
lemma layer_NN (hw : WellFormed h) {s : ℕ} (hs : s ≤ h.length) {v : List ℕ}
    (hv : v ∈ layer (h.take s)) : NN h s v := ((layer_iff h hw hs v).mp hv).1
lemma port_closed (s : ℕ) (u : List ℕ) (i : ℕ) (hn : NN h s (u ++ [i+1])) : NN h s (u ++ [i]) := by
  rcases hn with h1 | ⟨t, ht, j, hj, he⟩
  · simp at h1
  · have he2 := congrArg List.dropLast he
    rw [concat_dropLast, concat_dropLast] at he2
    have hij : i + 1 = j := by have := congrArg List.getLast? he; simpa using this
    exact Or.inr ⟨t, ht, i, by omega, by rw [he2]⟩
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async
open Classical
def phi : List ℕ → List ℕ
  | [] => []
  | c :: u => 0 :: c :: phi u
def hub (u : List ℕ) : List ℕ := phi u ++ [0]
def psi : List ℕ → List ℕ
  | _ :: c :: r => c :: psi r
  | _ => []
@[simp] lemma phi_nil : phi [] = [] := rfl
@[simp] lemma phi_cons (c : ℕ) (u : List ℕ) : phi (c :: u) = 0 :: c :: phi u := rfl
lemma phi_concat (u : List ℕ) (i : ℕ) : phi (u ++ [i]) = phi u ++ [0, i] := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [ih]
lemma length_phi (u : List ℕ) : (phi u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [ih]; ring
lemma length_hub (u : List ℕ) : (hub u).length = 2 * u.length + 1 := by
  simp [hub, length_phi]
lemma psi_phi (u : List ℕ) : psi (phi u) = u := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [psi, ih]
lemma psi_hub (u : List ℕ) : psi (hub u) = u := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [hub, psi] at ih ⊢; exact ih
lemma phi_inj {u v : List ℕ} (h : phi u = phi v) : u = v := by
  rw [← psi_phi u, ← psi_phi v, h]
lemma phi_ne_hub (u v : List ℕ) : phi u ≠ hub v := by
  intro h
  have := congrArg List.length h
  rw [length_phi, length_hub] at this; omega
lemma psi_concat (b : List ℕ) (j : ℕ) : psi (b ++ [j]) = psi b ∨ psi (b ++ [j]) = psi b ++ [j] := by
  induction b using psi.induct with
  | case1 x c r ih =>
    simp only [List.cons_append, psi]
    rcases ih with h | h <;> simp [h]
  | case2 l hl =>
    match l, hl with
    | [], _ => left; rfl
    | [x], _ => right; rfl
    | _ :: _ :: _, hl => exact absurd rfl (hl _ _ _)
lemma phi_prefix {w v : List ℕ} (h : phi w <+: phi v) : w <+: v := by
  induction w generalizing v with
  | nil => exact List.nil_prefix
  | cons c w ih =>
    cases v with
    | nil => simp at h
    | cons d v =>
      simp only [phi_cons, List.cons_prefix_cons] at h
      obtain ⟨-, rfl, h⟩ := h
      exact List.cons_prefix_cons.mpr ⟨rfl, ih h⟩
lemma phi_prefix_hub {w v : List ℕ} (h : phi w <+: hub v) : w <+: v := by
  rcases List.prefix_concat_iff.mp h with h1 | h1
  · exact absurd h1 (phi_ne_hub w v)
  · exact phi_prefix h1
lemma phi_prefix_mono {w v : List ℕ} (h : w <+: v) : phi w <+: phi v := by
  obtain ⟨r, rfl⟩ := h
  induction w with
  | nil => exact List.nil_prefix
  | cons c w ih => simp only [List.cons_append, phi_cons]; exact List.cons_prefix_cons.mpr ⟨rfl,
      List.cons_prefix_cons.mpr ⟨rfl, ih⟩⟩
lemma phi_prefix_hub_self (u : List ℕ) : phi u <+: hub u := List.prefix_append _ _
structure Base (S : Finset (List ℕ)) : Prop where
  root : [] ∈ S
  pre : ∀ a i, a ++ [i] ∈ S → a ∈ S
  port : ∀ a i, a ++ [i + 1] ∈ S → a ++ [i] ∈ S
def gnodes (S : Finset (List ℕ)) : Finset (List ℕ) := S.image phi ∪ S.image hub
lemma mem_gnodes (S : Finset (List ℕ)) (a : List ℕ) :
    a ∈ gnodes S ↔ ∃ u ∈ S, a = phi u ∨ a = hub u := by
  simp only [gnodes, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
lemma phi_eq_concat {w : List ℕ} {a : List ℕ} {i : ℕ} (h : phi w = a ++ [i]) :
    ∃ w' c, w = w' ++ [c] ∧ a = hub w' ∧ i = c := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', c, rfl⟩
  · simp at h
  · rw [List.concat_eq_append, phi_concat] at h
    rw [List.concat_eq_append]
    have h2 : (hub w' ++ [c]) = a ++ [i] := by rw [← h]; simp [hub]
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    simp at h4
    exact ⟨w', c, rfl, h3.symm, h4.symm⟩
lemma hub_eq_concat {w : List ℕ} {a : List ℕ} {i : ℕ} (h : hub w = a ++ [i]) :
    a = phi w ∧ i = 0 := by
  unfold hub at h
  obtain ⟨h3, h4⟩ := List.append_inj' h rfl
  simp at h4
  exact ⟨h3.symm, h4.symm⟩
lemma phi_child_mem (S : Finset (List ℕ)) (u : List ℕ) (j : ℕ) :
    phi u ++ [j] ∈ gnodes S ↔ j = 0 ∧ u ∈ S := by
  rw [mem_gnodes]
  constructor
  · rintro ⟨w, hw, h | h⟩
    · have := congrArg List.length h
      simp [length_phi] at this; omega
    · obtain ⟨h1, h2⟩ := hub_eq_concat h.symm
      exact ⟨h2, phi_inj h1 ▸ hw⟩
  · rintro ⟨rfl, hu⟩; exact ⟨u, hu, Or.inr rfl⟩
lemma hub_child_mem (S : Finset (List ℕ)) (u : List ℕ) (j : ℕ) :
    hub u ++ [j] ∈ gnodes S ↔ u ++ [j] ∈ S := by
  rw [mem_gnodes]
  constructor
  · rintro ⟨w, hw, h | h⟩
    · obtain ⟨w', c, rfl, h2, rfl⟩ := phi_eq_concat h.symm
      have : w' = u := by
        have := congrArg psi h2; rw [psi_hub, psi_hub] at this; exact this.symm
      subst this; exact hw
    · have := congrArg List.length h
      simp [length_hub] at this; omega
  · intro hu
    exact ⟨u ++ [j], hu, Or.inl (by rw [phi_concat]; simp [hub])⟩
def gtree (S : Finset (List ℕ)) (hS : Base S) : ExpTree where
  nodes := gnodes S
  root_mem := (mem_gnodes S []).mpr ⟨[], hS.root, Or.inl rfl⟩
  parent_mem := by
    intro a i h
    rw [mem_gnodes] at h ⊢
    obtain ⟨w, hw, h | h⟩ := h
    · obtain ⟨w', c, rfl, rfl, rfl⟩ := phi_eq_concat h.symm
      exact ⟨w', hS.pre _ _ hw, Or.inr rfl⟩
    · obtain ⟨rfl, -⟩ := hub_eq_concat h.symm
      exact ⟨w, hw, Or.inl rfl⟩
  ports_consecutive := by
    intro a i h
    rw [mem_gnodes] at h
    obtain ⟨w, hw, h | h⟩ := h
    · obtain ⟨w', c, rfl, rfl, rfl⟩ := phi_eq_concat h.symm
      exact (hub_child_mem S w' i).mpr (hS.port _ _ hw)
    · obtain ⟨-, h2⟩ := hub_eq_concat h.symm
      omega
lemma gtree_nodes (S : Finset (List ℕ)) (hS : Base S) : (gtree S hS).nodes = gnodes S := rfl
lemma card_gnodes (S : Finset (List ℕ)) : (gnodes S).card = 2 * S.card := by
  unfold gnodes
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun u v h => phi_inj h),
      Finset.card_image_of_injective _ (fun u v h => by
        have := congrArg psi h; rwa [psi_hub, psi_hub] at this)]
    ring
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨v, -, h⟩ := hb
    exact phi_ne_hub u v h.symm
lemma depth_gnodes (S : Finset (List ℕ)) :
    (gnodes S).sup List.length ≤ 2 * S.sup List.length + 1 := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨u, hu, rfl | rfl⟩ := (mem_gnodes S a).mp ha
  · have := Finset.le_sup (f := List.length) hu
    rw [length_phi]; omega
  · have := Finset.le_sup (f := List.length) hu
    rw [length_hub]; omega
lemma child_lt_card (T : ExpTree) (a : List ℕ) (i : ℕ) (h : a ++ [i] ∈ T.nodes) : i < T.nodes.card := by
  have hsub : (Finset.range (i+1)).image (fun j => a ++ [j]) ⊆ T.nodes := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have key : ∀ d, d ≤ i → a ++ [i - d] ∈ T.nodes := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih =>
        intro hd
        have := ih (by omega)
        have e : i - d = (i - (d+1)) + 1 := by omega
        rw [e] at this
        exact T.ports_consecutive _ _ this
    have := key (i - j) (by omega)
    rwa [show i - (i - j) = j by omega] at this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), Finset.card_range] at this
  omega
lemma deg_eq_filter (T : ExpTree) (a : List ℕ) (M : ℕ) (hM : T.nodes.card ≤ M) :
    T.deg a = ((Finset.range (M + 1)).filter (fun i => a ++ [i] ∈ T.nodes)).card := by
  unfold ExpTree.deg
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by have := child_lt_card T a i h2; omega, h2⟩
lemma deg_congr (T T' : ExpTree) (a : List ℕ) (h : ∀ i, a ++ [i] ∈ T.nodes ↔ a ++ [i] ∈ T'.nodes) :
    T.deg a = T'.deg a := by
  rw [deg_eq_filter T a (max T.nodes.card T'.nodes.card) (le_max_left _ _),
    deg_eq_filter T' a (max T.nodes.card T'.nodes.card) (le_max_right _ _)]
  congr 1
  ext i; simp [h i]
def Agree (T T' : ExpTree) (a : List ℕ) : Prop := ∀ i, a ++ [i] ∈ T.nodes ↔ a ++ [i] ∈ T'.nodes
lemma expStep_congr {k : ℕ} (T T' : ExpTree) (A : ExplorationAlgorithm k) (st : ExpState k) (i : Fin k)
    (h0 : Agree T T' []) (ha : Agree T T' (st.pos i))
    (hb : ∀ b, (b = (st.pos i).dropLast ∧ st.pos i ≠ []) ∨ (∃ j, b = st.pos i ++ [j] ∧ b ∈ T.nodes) →
      Agree T T' b) :
    expStep T A st i = expStep T' A st i := by
  have hd0 : T.deg [] = T'.deg [] := deg_congr T T' [] (fun j => by simpa using h0 j)
  unfold expStep
  simp only [hd0]
  cases hmv : A (T'.deg []) st.hist i with
  | none =>
    simp only
    split_ifs with hp
    · rfl
    · simp only [Option.map_some]
      rw [deg_congr T T' _ (hb _ (Or.inl ⟨rfl, hp⟩))]
  | some j =>
    simp only
    have hj := ha j
    by_cases hm : st.pos i ++ [j] ∈ T.nodes
    · rw [if_pos hm, if_pos (hj.mp hm)]
      simp only [Option.map_some]
      rw [deg_congr T T' _ (hb _ (Or.inr ⟨j, rfl, hm⟩))]
    · rw [if_neg hm, if_neg (fun h => hm (hj.mpr h))]; rfl
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async
open Classical
section Ctrl
variable {k : ℕ} (T : ExpTree) (A : ExplorationAlgorithm k) (Z : ℕ → Finset (List ℕ)) (H : ℕ)
  (i0 : Fin k)
def AllIn (st : ExpState k) (Zs : Finset (List ℕ)) : Prop := ∀ i, st.pos i ∈ Zs
def advP (st : ExpState k) (s s' : ℕ) : Prop := s ≤ s' ∧ (H ≤ s' ∨ ¬ AllIn st (Z (s'+1)))
lemma advP_ex (st : ExpState k) (s : ℕ) : ∃ s', advP Z H st s s' :=
  ⟨max s H, le_max_left _ _, Or.inl (le_max_right _ _)⟩
noncomputable def adv (st : ExpState k) (s : ℕ) : ℕ := Nat.find (advP_ex Z H st s)
noncomputable def pick (st : ExpState k) (a : ℕ) : Fin k :=
  if hx : ∃ i, st.pos i ∉ Z (a+1) then Classical.choose hx else i0
noncomputable def actv (st : ExpState k) (s : ℕ) : Fin k :=
  if adv Z H st s < H then pick Z i0 st (adv Z H st s) else i0
noncomputable def ctrl : ℕ → ExpState k × ℕ
  | 0 => (ExpState.init k, 0)
  | n+1 => ((expStep T A (ctrl n).1 (actv Z H i0 (ctrl n).1 (ctrl n).2)).getD (ctrl n).1,
      adv Z H (ctrl n).1 (ctrl n).2)
noncomputable def sig (n : ℕ) : Fin k := actv Z H i0 (ctrl T A Z H i0 n).1 (ctrl T A Z H i0 n).2
noncomputable def av (n : ℕ) : ℕ := adv Z H (ctrl T A Z H i0 n).1 (ctrl T A Z H i0 n).2
lemma adv_ge (st : ExpState k) (s : ℕ) : s ≤ adv Z H st s := (Nat.find_spec (advP_ex Z H st s)).1
lemma adv_allIn (st : ExpState k) (s s'' : ℕ) (h1 : s ≤ s'') (h2 : s'' < adv Z H st s) :
    AllIn st (Z (s''+1)) ∧ s'' < H := by
  have := Nat.find_min (advP_ex Z H st s) h2
  unfold advP at this
  push Not at this
  have := this h1
  exact ⟨this.2, this.1⟩
lemma adv_stop (st : ExpState k) (s : ℕ) (h : adv Z H st s < H) : ¬ AllIn st (Z (adv Z H st s + 1)) := by
  have := (Nat.find_spec (advP_ex Z H st s)).2
  rcases this with h1 | h1
  · exact absurd h1 (not_le.mpr h)
  · exact h1
lemma pick_spec (st : ExpState k) (s : ℕ) (h : adv Z H st s < H) :
    st.pos (actv Z H i0 st s) ∉ Z (adv Z H st s + 1) := by
  have hn := adv_stop Z H st s h
  unfold AllIn at hn
  push Not at hn
  unfold actv pick
  rw [if_pos h, dif_pos hn]
  exact Classical.choose_spec hn
lemma ctrl_succ_snd (n : ℕ) : (ctrl T A Z H i0 (n+1)).2 = av T A Z H i0 n := rfl
lemma av_mono (n : ℕ) : av T A Z H i0 n ≤ av T A Z H i0 (n+1) := by
  unfold av; rw [ctrl_succ_snd]; exact adv_ge Z H _ _
lemma av_mono' {m n : ℕ} (h : m ≤ n) : av T A Z H i0 m ≤ av T A Z H i0 n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact ih.trans (av_mono T A Z H i0 n)
lemma expRun_ctrl (n : ℕ) (hl : ∀ m < n, expStep T A (ctrl T A Z H i0 m).1 (sig T A Z H i0 m) ≠ none) :
    expRun T A (sig T A Z H i0) n = some (ctrl T A Z H i0 n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expRun, ih (fun m hm => hl m (by omega))]
    simp only [Option.bind_some]
    have := hl n (by omega)
    obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.mp this
    unfold sig at hst'
    show expStep T A (ctrl T A Z H i0 n).1 (actv Z H i0 (ctrl T A Z H i0 n).1 (ctrl T A Z H i0 n).2) =
      some ((expStep T A (ctrl T A Z H i0 n).1 (actv Z H i0 (ctrl T A Z H i0 n).1 (ctrl T A Z H i0 n).2)).getD _)
    rw [hst']; rfl
end Ctrl
lemma expStep_some {k : ℕ} (T : ExpTree) (A : ExplorationAlgorithm k) (st st' : ExpState k) (i : Fin k)
    (h : expStep T A st i = some st') :
    ∃ b, st'.pos = Function.update st.pos i b ∧ st'.visited = insert b st.visited ∧
      ((∃ j, b = st.pos i ++ [j] ∧ b ∈ T.nodes) ∨ (st.pos i ≠ [] ∧ b = (st.pos i).dropLast)) := by
  unfold expStep at h
  cases hmv : A (T.deg []) st.hist i with
  | none =>
    rw [hmv] at h
    simp only at h
    split_ifs at h with hp
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, Or.inr ⟨hp, rfl⟩⟩
  | some j =>
    rw [hmv] at h
    simp only at h
    split_ifs at h with hp
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, Or.inl ⟨j, rfl, hp⟩⟩
    · simp at h
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async CollectiveTreeExploration.Async.LB
open Classical
lemma wf_take {h : List Update} (hw : WellFormed h) (t : ℕ) : WellFormed (h.take t) := by
  intro p u hp
  exact hw p u (hp.trans (List.take_prefix _ _))
lemma take_len (h : List Update) : h.take h.length = h := List.take_of_length_le (le_refl _)
lemma NN_pre (h : List Update) (hw : WellFormed h) {s : ℕ} (hs : s ≤ h.length) (a : List ℕ) (i : ℕ)
    (hai : NN h s (a ++ [i])) : NN h s a := by
  rcases hai with h1 | ⟨t, ht, j, hj, he⟩
  · simp at h1
  · have he2 := congrArg List.dropLast he
    rw [concat_dropLast, concat_dropLast] at he2
    rw [he2]
    obtain ⟨hℓ, -⟩ := wf_step h hw t (by omega)
    exact NN_mono h (by omega) (layer_NN h hw (by omega) hℓ)
lemma base_treeNodes {p : List Update} (hw : WellFormed p) : Base (treeNodes p) := by
  have e : treeNodes p = treeNodes (p.take p.length) := by rw [take_len]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, mem_treeNodes p hw _ le_rfl]; exact Or.inl rfl
  · intro a i hai
    rw [e, mem_treeNodes p hw _ le_rfl] at hai ⊢
    exact NN_pre p hw le_rfl a i hai
  · intro a i hai
    rw [e, mem_treeNodes p hw _ le_rfl] at hai ⊢
    exact port_closed p _ a i hai
noncomputable def GT (p : List Update) (hw : WellFormed p) : ExpTree :=
  gtree (treeNodes p) (base_treeNodes hw)
lemma GT_nodes (p : List Update) (hw : WellFormed p) : (GT p hw).nodes = gnodes (treeNodes p) := rfl
def Zh (p : List Update) (j : ℕ) : Finset (List ℕ) := (layer (p.take j)).image phi
section Region
variable (h : List Update) (hw : WellFormed h)
include hw
lemma mem_tn_full (v : List ℕ) : v ∈ treeNodes h ↔ NN h h.length v := by
  have := mem_treeNodes h hw h.length le_rfl v
  rwa [take_len] at this
lemma mem_gn (j : ℕ) (hj : j ≤ h.length) (a : List ℕ) :
    a ∈ gnodes (treeNodes (h.take j)) ↔ ∃ u, NN h j u ∧ (a = phi u ∨ a = hub u) := by
  rw [mem_gnodes]
  simp only [mem_treeNodes h hw j hj]
lemma mem_gn_full (a : List ℕ) :
    a ∈ gnodes (treeNodes h) ↔ ∃ u, NN h h.length u ∧ (a = phi u ∨ a = hub u) := by
  rw [mem_gnodes]; simp only [mem_tn_full h hw]
def Rg (j : ℕ) (a : List ℕ) : Prop :=
  (∃ u, NN h j u ∧ (a = phi u ∨ a = hub u)) ∧ ∀ v ∈ layer (h.take j), phi v <+: a → a = phi v
lemma phi_Rg {j' j : ℕ} (hj' : j' ≤ j) (hj : j ≤ h.length) (v : List ℕ)
    (hv : v ∈ layer (h.take j')) : Rg h j (phi v) := by
  have hvN := layer_NN h hw (by omega) hv
  refine ⟨⟨v, NN_mono h hj' hvN, Or.inl rfl⟩, fun w hwL hpre => ?_⟩
  have hwv := phi_prefix hpre
  by_cases he : w = v
  · rw [he]
  · exact absurd hwL (proper_prefix_not_layer h hw hj' hj v hvN w hwv he)
lemma nil_Rg {j : ℕ} (hj : j ≤ h.length) : Rg h j [] := by
  have := phi_Rg h hw (Nat.zero_le j) hj [] (by simp [layer])
  simpa using this
lemma hub_not_layer {j : ℕ} {u : List ℕ} (hR : Rg h j (hub u)) : u ∉ layer (h.take j) := by
  intro hu
  have := hR.2 u hu (phi_prefix_hub_self u)
  exact phi_ne_hub u u this.symm
lemma Rg_step {j : ℕ} (hj : j ≤ h.length) (a b : List ℕ) (ha : Rg h j a)
    (hfree : ∀ v ∈ layer (h.take j), a ≠ phi v)
    (hb : (a ≠ [] ∧ b = a.dropLast) ∨ (∃ x, b = a ++ [x] ∧ b ∈ gnodes (treeNodes h))) :
    Rg h j b := by
  obtain ⟨⟨u, huN, hau⟩, hR⟩ := ha
  rcases hb with ⟨hne, rfl⟩ | ⟨x, rfl, hbm⟩
  · obtain ⟨b', y, rfl⟩ : ∃ b' y, a = b' ++ [y] := by
      rcases List.eq_nil_or_concat a with h1 | ⟨b', y, h1⟩
      · exact absurd h1 hne
      · exact ⟨b', y, by rw [h1, List.concat_eq_append]⟩
    rw [concat_dropLast]
    refine ⟨?_, fun v _ hpre => ?_⟩
    · rcases hau with h1 | h1
      · obtain ⟨w', c, rfl, h2, -⟩ := phi_eq_concat h1.symm
        exact ⟨w', NN_pre h hw hj w' c huN, Or.inr h2⟩
      · obtain ⟨h2, -⟩ := hub_eq_concat h1.symm
        exact ⟨u, huN, Or.inl h2⟩
    · exfalso
      have h3 := hR v ‹_› (hpre.trans (List.prefix_append _ _))
      have := congrArg List.length h3
      have := hpre.length_le
      simp at *; omega
  · rcases hau with rfl | rfl
    · 
      obtain ⟨u', hu'N, hb'⟩ := (mem_gn_full h hw _).mp hbm
      have hx0 : x = 0 := by
        have := (phi_child_mem (treeNodes h) u x).mp hbm
        exact this.1
      subst hx0
      refine ⟨⟨u, huN, Or.inr rfl⟩, fun v hv hpre => ?_⟩
      exfalso
      have hvu := phi_prefix_hub hpre
      by_cases he : v = u
      · subst he; exact hfree v hv rfl
      · exact proper_prefix_not_layer h hw le_rfl hj u huN v hvu he hv
    · have hul : u ∉ layer (h.take j) := hub_not_layer h hw ⟨⟨u, huN, Or.inr rfl⟩, hR⟩
      have hRM : RM h j u := by
        by_contra hc
        exact hul ((layer_iff h hw hj u).mpr ⟨huN, hc⟩)
      have hc : u ++ [x] ∈ treeNodes h := (hub_child_mem _ u x).mp hbm
      rw [mem_tn_full h hw] at hc
      have hcj := (children_stable h hw hj le_rfl u hRM x).mp hc
      have hbe : hub u ++ [x] = phi (u ++ [x]) := by rw [phi_concat]; simp [hub]
      rw [hbe]
      refine ⟨⟨u ++ [x], hcj, Or.inl rfl⟩, fun v hv hpre => ?_⟩
      have hvu := phi_prefix hpre
      by_cases he : v = u ++ [x]
      · rw [he]
      · exact absurd hv (proper_prefix_not_layer h hw le_rfl hj _ hcj v hvu he)
lemma Rg_agree {j t : ℕ} (hjt : j ≤ t) (ht : t ≤ h.length) (a : List ℕ) (ha : Rg h j a) :
    Agree (GT (h.take t) (wf_take hw t)) (GT h hw) a := by
  intro i
  rw [GT_nodes, GT_nodes]
  obtain ⟨⟨u, huN, hau⟩, hR⟩ := ha
  have htl : (h.take t).length = t := by simp; omega
  have eT : treeNodes (h.take t) = treeNodes ((h.take t).take t) := by
    rw [List.take_take, min_self]
  rcases hau with rfl | rfl
  · rw [phi_child_mem, phi_child_mem]
    have h1 : u ∈ treeNodes (h.take t) := (mem_treeNodes h hw t ht u).mpr (NN_mono h hjt huN)
    have h2 : u ∈ treeNodes h := by
      rw [mem_tn_full h hw]; exact NN_mono h (by omega) huN
    simp [h1, h2]
  · rw [hub_child_mem, hub_child_mem]
    have hul : u ∉ layer (h.take j) := hub_not_layer h hw ⟨⟨u, huN, Or.inr rfl⟩, hR⟩
    have hRM : RM h j u := by
      by_contra hc
      exact hul ((layer_iff h hw (by omega) u).mpr ⟨huN, hc⟩)
    rw [mem_treeNodes h hw t ht, mem_tn_full h hw,
      children_stable h hw hjt ht u hRM i, children_stable h hw (by omega) le_rfl u hRM i]
lemma hub_not_Rg {j : ℕ} (hj : j ≤ h.length) (u : List ℕ) (hu : u ∈ layer (h.take h.length)) :
    ¬ Rg h j (hub u) := by
  intro hR
  obtain ⟨⟨w, hwN, hw'⟩, -⟩ := id hR
  rcases hw' with h1 | h1
  · exact phi_ne_hub w u h1.symm
  · have : u = w := by have := congrArg psi h1; rwa [psi_hub, psi_hub] at this
    subst this
    have := persist h hw hj le_rfl u hwN hu
    exact hub_not_layer h hw hR this
end Region
lemma Agree_symm {T T' : ExpTree} {a : List ℕ} (h : Agree T T' a) : Agree T' T a :=
  fun i => (h i).symm
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async CollectiveTreeExploration.Async.LB
open Classical
section Run
variable (h : List Update) (hw : WellFormed h) {k : ℕ} (A : ExplorationAlgorithm k) (i0 : Fin k)
noncomputable abbrev CC (n : ℕ) := ctrl (GT h hw) A (Zh h) h.length i0 n
noncomputable abbrev AV (n : ℕ) := av (GT h hw) A (Zh h) h.length i0 n
noncomputable abbrev SG (n : ℕ) := sig (GT h hw) A (Zh h) h.length i0 n
lemma mem_Zh (p : List Update) (j : ℕ) (x : List ℕ) : x ∈ Zh p j ↔ ∃ v ∈ layer (p.take j), phi v = x := by
  simp [Zh]
include hw in
lemma free_of_pick (n : ℕ) (hn : AV h hw A i0 n < h.length) :
    ∀ v ∈ layer (h.take (AV h hw A i0 n + 1)), (CC h hw A i0 n).1.pos (SG h hw A i0 n) ≠ phi v := by
  intro v hv he
  have := pick_spec (Zh h) h.length i0 (CC h hw A i0 n).1 (CC h hw A i0 n).2 hn
  apply this
  rw [mem_Zh]
  exact ⟨v, hv, he.symm⟩
include hw in
lemma inv_region : ∀ n, AV h hw A i0 n < h.length → ∀ i, Rg h (AV h hw A i0 n + 1) ((CC h hw A i0 n).1.pos i) := by
  intro n
  induction n with
  | zero =>
    intro hn i
    exact nil_Rg h hw (by omega)
  | succ n ih =>
    intro hn i
    have hmono := av_mono (GT h hw) A (Zh h) h.length i0 n
    have hn0 : AV h hw A i0 n < h.length := by unfold AV at *; omega
    by_cases heq : AV h hw A i0 (n+1) = AV h hw A i0 n
    · rw [heq]
      have hst : (CC h hw A i0 (n+1)).1 = (expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n)).getD
          (CC h hw A i0 n).1 := rfl
      cases hs : expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n) with
      | none => rw [hst, hs]; exact ih hn0 i
      | some st' =>
        rw [hst, hs]
        simp only [Option.getD_some]
        obtain ⟨b, hpos, -, hb⟩ := expStep_some _ A _ _ _ hs
        rw [hpos]
        by_cases hi : i = SG h hw A i0 n
        · subst hi
          rw [Function.update_self]
          apply Rg_step h hw hn0 _ b (ih hn0 _) (free_of_pick h hw A i0 n hn0)
          rcases hb with ⟨j, rfl, hm⟩ | ⟨hne, rfl⟩
          · exact Or.inr ⟨j, rfl, hm⟩
          · exact Or.inl ⟨hne, rfl⟩
        · rw [Function.update_of_ne hi]; exact ih hn0 i
    · have hlt : AV h hw A i0 n < AV h hw A i0 (n+1) := lt_of_le_of_ne hmono (Ne.symm heq)
      have e1 : (CC h hw A i0 (n+1)).2 = AV h hw A i0 n := ctrl_succ_snd _ _ _ _ _ n
      have e2 : adv (Zh h) h.length (CC h hw A i0 (n+1)).1 (CC h hw A i0 (n+1)).2 = AV h hw A i0 (n+1) := rfl
      have := adv_allIn (Zh h) h.length (CC h hw A i0 (n+1)).1 (CC h hw A i0 (n+1)).2
        (AV h hw A i0 (n+1) - 1) (by rw [e1]; omega) (by rw [e2]; omega)
      obtain ⟨hall, -⟩ := this
      have he : AV h hw A i0 (n+1) - 1 + 1 = AV h hw A i0 (n+1) := by omega
      rw [he] at hall
      obtain ⟨v, hv, hve⟩ := (mem_Zh h _ _).mp (hall i)
      rw [← hve]
      exact phi_Rg h hw (Nat.le_succ _) hn v hv
include hw in
lemma step_Rg (n : ℕ) (hn : AV h hw A i0 n < h.length) (st' : ExpState k)
    (hs : expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n) = some st') (b : List ℕ)
    (hb : st'.pos = Function.update (CC h hw A i0 n).1.pos (SG h hw A i0 n) b)
    (hb2 : (∃ j, b = (CC h hw A i0 n).1.pos (SG h hw A i0 n) ++ [j] ∧ b ∈ (GT h hw).nodes) ∨
      ((CC h hw A i0 n).1.pos (SG h hw A i0 n) ≠ [] ∧ b = ((CC h hw A i0 n).1.pos (SG h hw A i0 n)).dropLast)) :
    Rg h (AV h hw A i0 n + 1) b := by
  apply Rg_step h hw hn _ b (inv_region h hw A i0 n hn _) (free_of_pick h hw A i0 n hn)
  rcases hb2 with ⟨j, rfl, hm⟩ | ⟨hne, rfl⟩
  · exact Or.inr ⟨j, rfl, hm⟩
  · exact Or.inl ⟨hne, rfl⟩
include hw in
lemma inv_visited : ∀ n, (∀ m < n, AV h hw A i0 m < h.length) →
    ∀ b ∈ (CC h hw A i0 n).1.visited, ∀ u ∈ layer (h.take h.length), b ≠ hub u := by
  intro n
  induction n with
  | zero =>
    intro _ b hb u _
    simp [CC, ctrl, ExpState.init] at hb
    subst hb
    intro he; have := congrArg List.length he; simp [length_hub] at this
  | succ n ih =>
    intro hall b hb u hu
    have hn : AV h hw A i0 n < h.length := hall n (by omega)
    have hst : (CC h hw A i0 (n+1)).1 = (expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n)).getD
        (CC h hw A i0 n).1 := rfl
    rw [hst] at hb
    cases hs : expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n) with
    | none => rw [hs] at hb; exact ih (fun m hm => hall m (by omega)) b hb u hu
    | some st' =>
      rw [hs] at hb
      simp only [Option.getD_some] at hb
      obtain ⟨b', hpos, hvis, hb2⟩ := expStep_some _ A _ _ _ hs
      rw [hvis, Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · intro he
        have hR := step_Rg h hw A i0 n hn st' hs b hpos hb2
        rw [he] at hR
        exact hub_not_Rg h hw (by omega) u hu hR
      · exact ih (fun m hm => hall m (by omega)) b hb u hu
include hw in
lemma layer_final_ne : (layer (h.take h.length)).Nonempty := by
  rcases Nat.eq_zero_or_pos h.length with h0 | hH
  · rw [h0]; simp [layer]
  have := (wf_step h hw (h.length - 1) (by omega)).2
  rwa [show h.length - 1 + 1 = h.length by omega] at this
include hw in
lemma unexplored (n : ℕ) (hall : ∀ m < n, AV h hw A i0 m < h.length) :
    ¬ (GT h hw).nodes ⊆ (CC h hw A i0 n).1.visited := by
  intro hsub
  obtain ⟨u, hu⟩ := layer_final_ne h hw
  have hun : hub u ∈ (GT h hw).nodes := by
    rw [GT_nodes, mem_gn_full h hw]
    exact ⟨u, layer_NN h hw le_rfl hu, Or.inr rfl⟩
  exact inv_visited h hw A i0 n hall _ (hsub hun) u hu rfl
include hw in
lemma run_eq (hA : LegalExploration A) :
    ∀ n, (∀ m < n, AV h hw A i0 m < h.length) →
      expRun (GT h hw) A (SG h hw A i0) n = some (CC h hw A i0 n).1 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hall
    have ih' := ih (fun m hm => hall m (by omega))
    have hleg := hA (GT h hw) (SG h hw A i0) n _ ih' (unexplored h hw A i0 n
      (fun m hm => hall m (by omega))) (SG h hw A i0 n)
    obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.mp hleg
    rw [expRun, ih']
    simp only [Option.bind_some]
    rw [hst']
    show some st' = some ((expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n)).getD _)
    unfold SG at hst'
    unfold SG CC
    rw [hst']; rfl
end Run
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async CollectiveTreeExploration.Async.LB
open Classical
noncomputable def xalg {k : ℕ} (A : ExplorationAlgorithm k) (i0 : Fin k) : FracAlg := fun p v =>
  if hwp : WellFormed p then
    if hex : ∃ n, p.length ≤ av (GT p hwp) A (Zh p) p.length i0 n then
      ((Finset.univ.filter (fun i =>
        psi ((ctrl (GT p hwp) A (Zh p) p.length i0 (Nat.find hex)).1.pos i) = v)).card : ℝ) / k
    else 0
  else 0
section Adv
variable {k : ℕ} (Z Z' : ℕ → Finset (List ℕ)) (H H' t : ℕ) (st : ExpState k) (s : ℕ)
lemma adv_congr_lt (hZ : ∀ j ≤ t, Z' j = Z j) (htH : t ≤ H) (hH' : H' = t)
    (hlt : adv Z H st s < t) : adv Z' H' st s = adv Z H st s := by
  rw [adv, Nat.find_eq_iff]
  refine ⟨⟨adv_ge Z H st s, Or.inr ?_⟩, fun n hn ⟨h1, h2⟩ => ?_⟩
  · rw [hZ _ (by omega)]; exact adv_stop Z H st s (by omega)
  · rcases h2 with h2 | h2
    · omega
    · rw [hZ _ (by omega)] at h2
      exact Nat.find_min (advP_ex Z H st s) hn ⟨h1, Or.inr h2⟩
lemma adv_congr_ge (hZ : ∀ j ≤ t, Z' j = Z j) (htH : t ≤ H) (hH' : H' = t) (hs : s < t)
    (hge : t ≤ adv Z H st s) : adv Z' H' st s = t := by
  rw [adv, Nat.find_eq_iff]
  refine ⟨⟨by omega, Or.inl (by omega)⟩, fun n hn ⟨h1, h2⟩ => ?_⟩
  rcases h2 with h2 | h2
  · omega
  · rw [hZ _ (by omega)] at h2
    have := Nat.find_min' (advP_ex Z H st s) ⟨h1, Or.inr h2⟩
    unfold adv at hge; omega
end Adv
section Cons
variable (h : List Update) (hw : WellFormed h) {k : ℕ} (A : ExplorationAlgorithm k) (i0 : Fin k)
include hw in
lemma terminates (hA : LegalExploration A)
    (hfin : movesToExplore A (GT h hw) (SG h hw A i0) ≠ ⊤) : ∃ n, h.length ≤ AV h hw A i0 n := by
  by_contra hne
  push Not at hne
  have hrun := run_eq h hw A i0 hA
  unfold movesToExplore at hfin
  have hS : {N : ℕ∞ | ∃ m : ℕ, N = m ∧ ExploredBy A (GT h hw) (SG h hw A i0) m}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, sInf_empty] at hfin
    exact hfin rfl
  obtain ⟨_, m, -, st, hst, hsub⟩ := hS
  rw [hrun m (fun m' _ => hne m')] at hst
  cases hst
  exact unexplored h hw A i0 m (fun m' _ => hne m') hsub
include hw in
lemma moves_lb (hA : LegalExploration A) (hex : ∃ n, h.length ≤ AV h hw A i0 n) :
    ((Nat.find hex + 1 : ℕ) : ℕ∞) ≤ movesToExplore A (GT h hw) (SG h hw A i0) := by
  unfold movesToExplore
  apply le_sInf
  rintro _ ⟨m, rfl, st, hst, hsub⟩
  by_contra hc
  push Not at hc
  have hm : m ≤ Nat.find hex := by have := Nat.cast_lt.mp hc; omega
  have hall : ∀ m' < m, AV h hw A i0 m' < h.length := by
    intro m' hm'
    have := Nat.find_min hex (show m' < Nat.find hex by omega)
    omega
  rw [run_eq h hw A i0 hA m hall] at hst
  cases hst
  exact unexplored h hw A i0 m hall hsub
variable (t : ℕ) (ht : t ≤ h.length)
noncomputable abbrev CP (n : ℕ) :=
  ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n
lemma Zh_take (j : ℕ) (hj : j ≤ t) : Zh (h.take t) j = Zh h j := by
  simp [Zh, List.take_take, min_eq_left hj]
include ht in
lemma len_take : (h.take t).length = t := by simp; omega
include ht in
lemma cons_step (n : ℕ) (hn : AV h hw A i0 n < t) (heq : ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n = CC h hw A i0 n) :
    ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 (n+1) = CC h hw A i0 (n+1) := by
  have hZ : ∀ j ≤ t, Zh (h.take t) j = Zh h j := fun j hj => Zh_take h t j hj
  have hlen := len_take h t ht
  have hadv : adv (Zh (h.take t)) (h.take t).length (CC h hw A i0 n).1 (CC h hw A i0 n).2 =
      AV h hw A i0 n :=
    adv_congr_lt (Zh h) (Zh (h.take t)) h.length (h.take t).length t (CC h hw A i0 n).1
      (CC h hw A i0 n).2 hZ ht hlen hn
  have hnH : AV h hw A i0 n < h.length := by omega
  have hact : actv (Zh (h.take t)) (h.take t).length i0 (CC h hw A i0 n).1 (CC h hw A i0 n).2 =
      SG h hw A i0 n := by
    unfold SG sig actv
    rw [hadv]
    have e1 : AV h hw A i0 n < (h.take t).length := by omega
    change (if AV h hw A i0 n < (h.take t).length then
      pick (Zh (h.take t)) i0 (CC h hw A i0 n).1 (AV h hw A i0 n) else i0) =
      (if AV h hw A i0 n < h.length then pick (Zh h) i0 (CC h hw A i0 n).1 (AV h hw A i0 n) else i0)
    rw [if_pos e1, if_pos hnH]
    unfold pick
    rw [hZ _ (by omega)]
  have hR := inv_region h hw A i0 n hnH
  have hstep : expStep (GT (h.take t) (wf_take hw t)) A (CC h hw A i0 n).1 (SG h hw A i0 n) =
      expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n) := by
    symm
    apply expStep_congr
    · exact Agree_symm (Rg_agree h hw (by omega : AV h hw A i0 n + 1 ≤ t) ht [] (nil_Rg h hw (by omega)))
    · exact Agree_symm (Rg_agree h hw (by omega : AV h hw A i0 n + 1 ≤ t) ht _ (hR _))
    · intro b hb
      apply Agree_symm
      apply Rg_agree h hw (by omega : AV h hw A i0 n + 1 ≤ t) ht
      apply Rg_step h hw (by omega) _ b (hR _) (free_of_pick h hw A i0 n hnH)
      rcases hb with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨j, h1, h2⟩
  change ((expStep _ A (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).1 (actv (Zh (h.take t)) (h.take t).length i0
      (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).1 (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).2)).getD (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).1,
      adv (Zh (h.take t)) (h.take t).length (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).1 (ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n).2) =
    ((expStep (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n)).getD (CC h hw A i0 n).1, AV h hw A i0 n)
  rw [heq, hact, hadv, hstep]
variable (hex : ∃ n, h.length ≤ AV h hw A i0 n)
include ht hex
lemma ex_t : ∃ n, t ≤ AV h hw A i0 n := by
  obtain ⟨n, hn⟩ := hex; exact ⟨n, by omega⟩
lemma cons_all : ∀ n ≤ Nat.find (ex_t h hw A i0 t ht hex),
    ctrl (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 n = CC h hw A i0 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hlt : AV h hw A i0 n < t := by
      have := Nat.find_min (ex_t h hw A i0 t ht hex) (show n < _ by omega); omega
    exact cons_step h hw A i0 t ht n hlt (ih (by omega))
lemma snd_lt (hpos : 0 < t) : (CC h hw A i0 (Nat.find (ex_t h hw A i0 t ht hex))).2 < t := by
  rcases Nat.eq_zero_or_pos (Nat.find (ex_t h hw A i0 t ht hex)) with h0 | h0
  · rw [h0]; exact hpos
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find (ex_t h hw A i0 t ht hex) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [hm, ctrl_succ_snd]
    have := Nat.find_min (ex_t h hw A i0 t ht hex) (show m < _ by omega)
    unfold AV at this; omega
lemma xalg_take (v : List ℕ) :
    xalg A i0 (h.take t) v =
      ((Finset.univ.filter (fun i =>
        psi ((CC h hw A i0 (Nat.find (ex_t h hw A i0 t ht hex))).1.pos i) = v)).card : ℝ) / k := by
  have hZ : ∀ j ≤ t, Zh (h.take t) j = Zh h j := fun j hj => Zh_take h t j hj
  have hlen := len_take h t ht
  set N := Nat.find (ex_t h hw A i0 t ht hex) with hN
  have key_lt : ∀ n < N, av (GT (h.take t) (wf_take hw t)) A (Zh (h.take t))
      (h.take t).length i0 n < t := by
    intro n hn
    have hlt := Nat.find_min (ex_t h hw A i0 t ht hex) hn
    push Not at hlt
    unfold av
    rw [cons_all h hw A i0 t ht hex n (by omega)]
    rw [adv_congr_lt (Zh h) (Zh (h.take t)) h.length (h.take t).length t _ _ hZ ht hlen hlt]
    exact hlt
  have key_N : t ≤ av (GT (h.take t) (wf_take hw t)) A (Zh (h.take t)) (h.take t).length i0 N := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · omega
    · unfold av
      rw [cons_all h hw A i0 t ht hex N le_rfl]
      rw [adv_congr_ge (Zh h) (Zh (h.take t)) h.length (h.take t).length t _ _ hZ ht hlen
        (snd_lt h hw A i0 t ht hex hpos) (Nat.find_spec (ex_t h hw A i0 t ht hex))]
  have hexp : ∃ n, (h.take t).length ≤ av (GT (h.take t) (wf_take hw t)) A (Zh (h.take t))
      (h.take t).length i0 n := ⟨N, by omega⟩
  have hfind : Nat.find hexp = N := by
    rw [Nat.find_eq_iff]
    refine ⟨by omega, fun n hn => ?_⟩
    have := key_lt n hn
    omega
  unfold xalg
  rw [dif_pos (wf_take hw t), dif_pos hexp, hfind, cons_all h hw A i0 t ht hex N le_rfl]
lemma allIn_N : ∀ i, psi ((CC h hw A i0 (Nat.find (ex_t h hw A i0 t ht hex))).1.pos i) ∈
    layer (h.take t) := by
  intro i
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    have : Nat.find (ex_t h hw A i0 0 ht hex) = 0 := by
      rw [Nat.find_eq_zero]; exact Nat.zero_le _
    rw [this]
    simp [CC, ctrl, ExpState.init, psi, layer]
  · have hs := snd_lt h hw A i0 t ht hex hpos
    have hge := Nat.find_spec (ex_t h hw A i0 t ht hex)
    obtain ⟨hall, -⟩ := adv_allIn (Zh h) h.length (CC h hw A i0 (Nat.find (ex_t h hw A i0 t ht hex))).1
      (CC h hw A i0 (Nat.find (ex_t h hw A i0 t ht hex))).2 (t - 1) (by omega)
      (lt_of_lt_of_le (Nat.sub_lt hpos one_pos) hge)
    rw [show t - 1 + 1 = t by omega] at hall
    obtain ⟨v, hv, hve⟩ := (mem_Zh h _ _).mp (hall i)
    rw [← hve, psi_phi]; exact hv
end Cons
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async CollectiveTreeExploration.Async.LB
open Classical
def ind (q u : List ℕ) : ℝ := if u <+: q then 1 else 0
lemma one_edge (U : Finset (List ℕ)) (q : List ℕ) (x : ℕ) :
    ∑ u ∈ U, |ind q u - ind (q ++ [x]) u| ≤ 1 := by
  have hle : ∀ u ∈ U, |ind q u - ind (q ++ [x]) u| ≤ if u = q ++ [x] then 1 else 0 := by
    intro u _
    unfold ind
    by_cases h1 : u <+: q
    · have h2 : u <+: q ++ [x] := h1.trans (List.prefix_append _ _)
      simp [h1, h2]; split_ifs <;> norm_num
    · by_cases h2 : u = q ++ [x]
      · subst h2; simp [h1]
      · have h3 : ¬ u <+: q ++ [x] := by
          intro h3; rcases List.prefix_concat_iff.mp h3 with h4 | h4
          · exact h2 h4
          · exact h1 h4
        simp [h1, h2, h3]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num
lemma psi_step (U : Finset (List ℕ)) (a b : List ℕ)
    (hb : (∃ j, b = a ++ [j]) ∨ (a ≠ [] ∧ b = a.dropLast)) :
    ∑ u ∈ U, |ind (psi a) u - ind (psi b) u| ≤ 1 := by
  rcases hb with ⟨j, rfl⟩ | ⟨hne, rfl⟩
  · rcases psi_concat a j with h | h
    · rw [h]; simp
    · rw [h]; exact one_edge U _ j
  · obtain ⟨b', y, rfl⟩ : ∃ b' y, a = b' ++ [y] := by
      rcases List.eq_nil_or_concat a with h1 | ⟨b', y, h1⟩
      · exact absurd h1 hne
      · exact ⟨b', y, by rw [h1, List.concat_eq_append]⟩
    rw [concat_dropLast]
    rcases psi_concat b' y with h | h
    · rw [h]; simp
    · rw [h]
      have := one_edge U (psi b') y
      calc ∑ u ∈ U, |ind (psi b' ++ [y]) u - ind (psi b') u|
          = ∑ u ∈ U, |ind (psi b') u - ind (psi b' ++ [y]) u| := by
            congr 1; ext u; rw [abs_sub_comm]
        _ ≤ 1 := this
lemma step_sum {k : ℕ} (T : ExpTree) (A : ExplorationAlgorithm k) (st : ExpState k) (i : Fin k)
    (U : Finset (List ℕ)) :
    ∑ u ∈ U, ∑ j, |ind (psi (st.pos j)) u - ind (psi (((expStep T A st i).getD st).pos j)) u| ≤ 1 := by
  cases hs : expStep T A st i with
  | none => simp
  | some st' =>
    simp only [Option.getD_some]
    obtain ⟨b, hpos, -, hb⟩ := expStep_some T A st st' i hs
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · rw [hpos, Function.update_self]
      apply psi_step
      rcases hb with ⟨j, h1, -⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨j, h1⟩
      · exact Or.inr ⟨h1, h2⟩
    · intro j _ hj
      rw [hpos, Function.update_of_ne hj]; simp
    · intro h; exact absurd (Finset.mem_univ i) h
lemma telescope {k : ℕ} (P : ℕ → Fin k → List ℕ) (U : Finset (List ℕ))
    (hstep : ∀ n, ∑ u ∈ U, ∑ i, |ind (P n i) u - ind (P (n+1) i) u| ≤ 1) :
    ∀ n1 n2, n1 ≤ n2 → ∑ u ∈ U, ∑ i, |ind (P n1 i) u - ind (P n2 i) u| ≤ (n2 : ℝ) - n1 := by
  intro n1 n2 h
  induction n2, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 : ∑ u ∈ U, ∑ i, |ind (P n1 i) u - ind (P (n+1) i) u| ≤
        ∑ u ∈ U, ∑ i, (|ind (P n1 i) u - ind (P n i) u| + |ind (P n i) u - ind (P (n+1) i) u|) := by
      apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro i _
      exact abs_sub_le _ _ _
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_add_distrib), Finset.sum_add_distrib] at h1
    have := hstep n
    push_cast
    linarith
lemma nodeMass_eq {k : ℕ} (S : Finset (List ℕ)) (P : Fin k → List ℕ) (hP : ∀ i, P i ∈ S) (u : List ℕ) :
    nodeMass S (fun v => ((Finset.univ.filter (fun i => P i = v)).card : ℝ) / k) u =
      (∑ i, ind (P i) u) / k := by
  unfold nodeMass
  have : ∀ v ∈ S, (if u <+: v then ((Finset.univ.filter (fun i => P i = v)).card : ℝ) / k else 0) =
      (∑ i, if P i = v then ind v u else 0) / k := by
    intro v _
    rw [Finset.card_filter]
    push_cast
    unfold ind
    split_ifs with h
    · congr 1
    · simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  rw [if_pos (hP i)]
lemma transport_le {k : ℕ} (hk : 1 ≤ k) (S : Finset (List ℕ)) (P Q : Fin k → List ℕ)
    (hP : ∀ i, P i ∈ S) (hQ : ∀ i, Q i ∈ S) :
    transport S (fun v => ((Finset.univ.filter (fun i => P i = v)).card : ℝ) / k)
      (fun v => ((Finset.univ.filter (fun i => Q i = v)).card : ℝ) / k) ≤
    (∑ u ∈ ancestors S, ∑ i, |ind (P i) u - ind (Q i) u|) / k := by
  unfold transport
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro u _
  rw [nodeMass_eq S P hP, nodeMass_eq S Q hQ, ← sub_div, abs_div, abs_of_pos hk', ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hk'.le
  exact Finset.abs_sum_le_sum_abs _ _
end CollectiveTreeExploration.Async.ACTE


namespace CollectiveTreeExploration.Async.ACTE
open CollectiveTreeExploration.Async CollectiveTreeExploration.Async.LB
open Classical
open scoped ENNReal
lemma find_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ n, p n ↔ q n)
    (hp : ∃ n, p n) (hq : ∃ n, q n) : Nat.find hp = Nat.find hq :=
  le_antisymm (Nat.find_min' hp ((hpq _).mpr (Nat.find_spec hq)))
    (Nat.find_min' hq ((hpq _).mp (Nat.find_spec hp)))
lemma isConfig_of {k : ℕ} (hk : 1 ≤ k) (L : Finset (List ℕ)) (P : Fin k → List ℕ) (hall : ∀ i, P i ∈ L) :
    IsConfig L (fun v => ((Finset.univ.filter (fun i => P i = v)).card : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun v => by positivity, fun v hv => ?_, ?_⟩
  · have : (Finset.univ.filter (fun i => P i = v)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i _ he; exact hv (he ▸ hall i)
    simp only [this, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun i _ => hall i)]
    rw [Finset.card_univ, Fintype.card_fin]
    field_simp
section Main
variable (h : List Update) (hw : WellFormed h) {k : ℕ} (A : ExplorationAlgorithm k) (i0 : Fin k)
  (hex : ∃ n, h.length ≤ AV h hw A i0 n)
include hw hex
lemma exG (t : ℕ) : ∃ n, min t h.length ≤ AV h hw A i0 n := by
  obtain ⟨n, hn⟩ := hex; exact ⟨n, by omega⟩
noncomputable def GG (t : ℕ) : ℕ := Nat.find (exG h hw A i0 hex t)
lemma GG_eq (t : ℕ) (ht : t ≤ h.length) : GG h hw A i0 hex t = Nat.find (ex_t h hw A i0 t ht hex) :=
  find_congr (p := fun n => min t h.length ≤ AV h hw A i0 n) (q := fun n => t ≤ AV h hw A i0 n)
    (fun n => by rw [min_eq_left ht]) _ _
lemma GG_mono (t : ℕ) : GG h hw A i0 hex t ≤ GG h hw A i0 hex (t+1) := by
  unfold GG
  apply Nat.find_mono
  intro n hn; omega
lemma cost_term (hk : 1 ≤ k) (t : ℕ) (ht : t < h.length) :
    transport (layer (h.take t) ∪ layer (h.take (t+1))) (xalg A i0 (h.take t)) (xalg A i0 (h.take (t+1)))
      ≤ ((GG h hw A i0 hex (t+1) : ℝ) - GG h hw A i0 hex t) / k := by
  have e1 : xalg A i0 (h.take t) = fun v =>
      ((Finset.univ.filter (fun i => psi ((CC h hw A i0 (GG h hw A i0 hex t)).1.pos i) = v)).card : ℝ) / k := by
    funext v; rw [xalg_take h hw A i0 t ht.le hex v, GG_eq h hw A i0 hex t ht.le]
  have e2 : xalg A i0 (h.take (t+1)) = fun v =>
      ((Finset.univ.filter (fun i => psi ((CC h hw A i0 (GG h hw A i0 hex (t+1))).1.pos i) = v)).card : ℝ) / k := by
    funext v; rw [xalg_take h hw A i0 (t+1) ht hex v, GG_eq h hw A i0 hex (t+1) ht]
  rw [e1, e2]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (transport_le hk _ _ _ (fun i => ?_) (fun i => ?_)).trans ?_
  · apply Finset.mem_union_left
    rw [GG_eq h hw A i0 hex t ht.le]; exact allIn_N h hw A i0 t ht.le hex i
  · apply Finset.mem_union_right
    rw [GG_eq h hw A i0 hex (t+1) ht]; exact allIn_N h hw A i0 (t+1) ht hex i
  apply div_le_div_of_nonneg_right _ hk'.le
  apply telescope (fun n i => psi ((CC h hw A i0 n).1.pos i)) _ _ _ _ (GG_mono h hw A i0 hex t)
  intro n
  exact step_sum (GT h hw) A (CC h hw A i0 n).1 (SG h hw A i0 n) _
lemma cost_le (hk : 1 ≤ k) : cost (xalg A i0) h ≤ (GG h hw A i0 hex h.length : ℝ) / k := by
  unfold cost
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc ∑ t ∈ Finset.range h.length, transport (layer (h.take t) ∪ layer (h.take (t+1)))
        (xalg A i0 (h.take t)) (xalg A i0 (h.take (t+1)))
      ≤ ∑ t ∈ Finset.range h.length, (((GG h hw A i0 hex (t+1) : ℝ) - GG h hw A i0 hex t) / k) :=
        Finset.sum_le_sum (fun t ht => cost_term h hw A i0 hex hk t (Finset.mem_range.mp ht))
    _ = ((GG h hw A i0 hex h.length : ℝ) - GG h hw A i0 hex 0) / k := by
        rw [← Finset.sum_div, Finset.sum_range_sub (fun t => (GG h hw A i0 hex t : ℝ))]
    _ ≤ (GG h hw A i0 hex h.length : ℝ) / k := by
        apply div_le_div_of_nonneg_right _ hk'.le
        have : (0 : ℝ) ≤ GG h hw A i0 hex 0 := Nat.cast_nonneg _
        linarith
omit hex in
lemma depth_pos (hH : 1 ≤ h.length) : 1 ≤ depth h := by
  obtain ⟨v, hv⟩ := (wf_step h hw 0 (by omega)).2
  have hl0 := (wf_step h hw 0 (by omega)).1
  have hu0 : ul h 0 = [] := by simpa [layer] using hl0
  rw [layer_iff h hw (by omega)] at hv
  have hvne : v ≠ [] := by
    intro he; apply hv.2; exact ⟨0, by omega, by rw [he, hu0]⟩
  have hvT : v ∈ treeNodes h := by
    rw [mem_tn_full h hw]; exact NN_mono h (by omega) hv.1
  have := Finset.le_sup (f := List.length) hvT
  unfold depth
  have : 1 ≤ v.length := by
    rcases v with _ | ⟨a, v⟩
    · exact absurd rfl hvne
    · simp
  omega
lemma feasible_one (hk : 1 ≤ k) : IsConfig (layer h) (xalg A i0 h) := by
  have ht : h.length ≤ h.length := le_rfl
  have e : h.take h.length = h := take_len h
  have hx : ∀ v, xalg A i0 (h.take h.length) v =
      ((Finset.univ.filter (fun i =>
        psi ((CC h hw A i0 (Nat.find (ex_t h hw A i0 h.length ht hex))).1.pos i) = v)).card : ℝ) / k :=
    fun v => xalg_take h hw A i0 h.length ht hex v
  have hall := allIn_N h hw A i0 h.length ht hex
  rw [e] at hx hall
  have hf : xalg A i0 h = fun v => ((Finset.univ.filter (fun i =>
        psi ((CC h hw A i0 (Nat.find (ex_t h hw A i0 h.length ht hex))).1.pos i) = v)).card : ℝ) / k :=
    funext hx
  rw [hf]
  exact isConfig_of hk _ _ hall
end Main
end CollectiveTreeExploration.Async.ACTE
open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem acte_solution (k : ℕ) (hk : 1 ≤ k) (A : ExplorationAlgorithm k)
    (hA : LegalExploration A) (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ (T : ExpTree) (σ : ℕ → Fin k),
      ((movesToExplore A T σ : ℕ∞) : ℝ≥0∞) ≤
        2 * (T.size : ℝ≥0∞) + ENNReal.ofReal r * (k : ℝ≥0∞) * (T.depth : ℝ≥0∞)) :
    ∃ x : LB.FracAlg, LB.Feasible x ∧ LB.HasOverhead (4 / (k : ℝ)) (3 * r) x := by
  let i0 : Fin k := ⟨0, hk⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hreal : ∀ (T : ExpTree) (σ : ℕ → Fin k) (N : ℕ), ((N : ℕ∞) ≤ movesToExplore A T σ) →
      (N : ℝ) ≤ 2 * T.size + r * k * T.depth := by
    intro T σ N hN
    have h1 := (ENat.toENNReal_le.mpr hN).trans (hbound T σ)
    have e1 : (2 : ℝ≥0∞) * T.size = ENNReal.ofReal (2 * T.size) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    have e2 : ENNReal.ofReal r * k * T.depth = ENNReal.ofReal (r * k * T.depth) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr]; simp
    have hR : 2 * (T.size : ℝ≥0∞) + ENNReal.ofReal r * (k : ℝ≥0∞) * (T.depth : ℝ≥0∞) =
        ENNReal.ofReal (2 * T.size + r * k * T.depth) := by
      rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [hR, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hfin : ∀ (T : ExpTree) (σ : ℕ → Fin k), movesToExplore A T σ ≠ ⊤ := by
    intro T σ he
    have := hbound T σ
    rw [he] at this
    have hlt : 2 * (T.size : ℝ≥0∞) + ENNReal.ofReal r * (k : ℝ≥0∞) * (T.depth : ℝ≥0∞) < ⊤ := by
      apply ENNReal.add_lt_top.mpr
      constructor
      · exact ENNReal.mul_lt_top (by simp) (by simp)
      · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
    have := lt_of_le_of_lt this hlt
    simp at this
  refine ⟨CollectiveTreeExploration.Async.ACTE.xalg A i0, ?_, ?_⟩
  · intro h hw
    have hex := CollectiveTreeExploration.Async.ACTE.terminates h hw A i0 hA (hfin _ _)
    exact CollectiveTreeExploration.Async.ACTE.feasible_one h hw A i0 hex hk
  · intro h hw
    rcases Nat.eq_zero_or_pos h.length with h0 | hH
    · unfold LB.cost; rw [h0]; simp
      have : (0 : ℝ) ≤ 4 / k * (LB.numNodes h : ℝ) := by positivity
      have : (0 : ℝ) ≤ 3 * r * (LB.depth h : ℝ) := by positivity
      linarith
    have hex := CollectiveTreeExploration.Async.ACTE.terminates h hw A i0 hA (hfin _ _)
    have hc := CollectiveTreeExploration.Async.ACTE.cost_le h hw A i0 hex hk
    have hlb := CollectiveTreeExploration.Async.ACTE.moves_lb h hw A i0 hA hex
    have hN := hreal _ _ _ hlb
    have hGG : CollectiveTreeExploration.Async.ACTE.GG h hw A i0 hex h.length = Nat.find hex :=
      CollectiveTreeExploration.Async.ACTE.find_congr
        (p := fun n => min h.length h.length ≤ CollectiveTreeExploration.Async.ACTE.AV h hw A i0 n)
        (q := fun n => h.length ≤ CollectiveTreeExploration.Async.ACTE.AV h hw A i0 n)
        (fun n => by rw [min_self]) _ _
    rw [hGG] at hc
    have hsize : ((CollectiveTreeExploration.Async.ACTE.GT h hw).size : ℝ) = 2 * LB.numNodes h := by
      unfold ExpTree.size LB.numNodes
      rw [CollectiveTreeExploration.Async.ACTE.GT_nodes, CollectiveTreeExploration.Async.ACTE.card_gnodes]
      push_cast; ring
    have hdepth : ((CollectiveTreeExploration.Async.ACTE.GT h hw).depth : ℝ) ≤ 2 * LB.depth h + 1 := by
      unfold ExpTree.depth LB.depth
      rw [CollectiveTreeExploration.Async.ACTE.GT_nodes]
      exact_mod_cast CollectiveTreeExploration.Async.ACTE.depth_gnodes _
    have hD := CollectiveTreeExploration.Async.ACTE.depth_pos h hw hH
    have hD' : (1 : ℝ) ≤ LB.depth h := by exact_mod_cast hD
    push_cast at hN
    rw [hsize] at hN
    have h3 : r * k * ((CollectiveTreeExploration.Async.ACTE.GT h hw).depth : ℝ) ≤ r * k * (2 * LB.depth h + 1) :=
      mul_le_mul_of_nonneg_left hdepth (by positivity)
    have h4 : r * k * (2 * (LB.depth h : ℝ) + 1) ≤ k * (3 * r * LB.depth h) := by
      have : 0 ≤ r * k := by positivity
      nlinarith
    have hfinal : (Nat.find hex : ℝ) ≤ 4 * LB.numNodes h + k * (3 * r * LB.depth h) := by nlinarith
    calc LB.cost (CollectiveTreeExploration.Async.ACTE.xalg A i0) h ≤ (Nat.find hex : ℝ) / k := hc
      _ ≤ (4 * LB.numNodes h + k * (3 * r * LB.depth h)) / k := div_le_div_of_nonneg_right hfinal hk'.le
      _ = 4 / k * LB.numNodes h + 3 * r * LB.depth h := by field_simp


open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 1 ≤ k) (A : ExplorationAlgorithm k)
    (hA : LegalExploration A) (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ (T : ExpTree) (σ : ℕ → Fin k),
      ((movesToExplore A T σ : ℕ∞) : ℝ≥0∞) ≤
        2 * (T.size : ℝ≥0∞) + ENNReal.ofReal r * (k : ℝ≥0∞) * (T.depth : ℝ≥0∞)) :
    ∃ x : LB.FracAlg, LB.Feasible x ∧ LB.HasOverhead (4 / (k : ℝ)) (3 * r) x :=
  acte_solution k hk A hA r hr hbound
