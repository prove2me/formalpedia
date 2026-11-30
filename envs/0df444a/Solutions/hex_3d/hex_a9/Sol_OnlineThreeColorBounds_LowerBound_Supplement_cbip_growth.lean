-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.Supplement.cbip_growth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:10:00.905053+00:00
-- url     : https://prove2.me/submissions/29b33a88-4747-4e99-ac76-44dd5e11a6b4

import Definitions.hex_eb.hex_cd.Def_OnlineThreeColorBounds_LowerBound_Supplement_Graphs
set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound.Supplement
namespace OTCX32

open OnlineThreeColorBounds.LowerBound

variable {n : ℕ}

def R (G : SimpleGraph (Fin n)) (t u w : Fin n) : Prop :=
  ∃ hu : u ≤ t, ∃ hw : w ≤ t,
    (G.induce {j : Fin n | j ≤ t}).Reachable ⟨u, hu⟩ ⟨w, hw⟩

theorem R_refl (G : SimpleGraph (Fin n)) {t u : Fin n} (hu : u ≤ t) : R G t u u :=
  ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

theorem R_symm (G : SimpleGraph (Fin n)) {t u w : Fin n} (h : R G t u w) : R G t w u := by
  obtain ⟨hu, hw, r⟩ := h; exact ⟨hw, hu, r.symm⟩

theorem R_trans (G : SimpleGraph (Fin n)) {t u v w : Fin n} (h1 : R G t u v) (h2 : R G t v w) :
    R G t u w := by
  obtain ⟨hu, hv, r1⟩ := h1; obtain ⟨_, hw, r2⟩ := h2; exact ⟨hu, hw, r1.trans r2⟩

theorem R_mono (G : SimpleGraph (Fin n)) {t t' u w : Fin n} (htt : t ≤ t') (h : R G t u w) :
    R G t' u w := by
  obtain ⟨hu, hw, r⟩ := h
  have hs : {j : Fin n | j ≤ t} ⊆ {j : Fin n | j ≤ t'} := fun j hj => le_trans hj htt
  exact ⟨le_trans hu htt, le_trans hw htt, r.map (G.induceHomOfLE hs).toHom⟩

theorem fin2_ne (a b c : Fin 2) (hab : a ≠ b) : (a = c ↔ ¬ b = c) := by revert a b c; decide

theorem fin2_ne2 (a b c : Fin 2) (hab : a ≠ b) (hbc : b ≠ c) : a = c := by revert a b c; decide

theorem walk_parity (G : SimpleGraph (Fin n)) (Col : G.Coloring (Fin 2)) (S : Set (Fin n))
    {x y : S} (p : (G.induce S).Walk x y) : (Col x.val = Col y.val ↔ Even p.length) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rename_i a b c
    have h1 : Col a.val ≠ Col b.val := Col.valid hadj
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    exact fin2_ne _ _ _ h1

section Core

variable (G : SimpleGraph (Fin n)) (Col : G.Coloring (Fin 2)) (c : Fin n → ℕ)

noncomputable def E (t v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun w => R G t v w ∧ Col w = Col v)

noncomputable def O (t v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun w => R G t v w ∧ Col w ≠ Col v)

theorem mem_E {t v w : Fin n} : w ∈ E G Col t v ↔ R G t v w ∧ Col w = Col v := by
  classical unfold E; simp

theorem mem_O {t v w : Fin n} : w ∈ O G Col t v ↔ R G t v w ∧ Col w ≠ Col v := by
  classical unfold O; simp

theorem core
    (H1 : ∀ u : Fin n, ∀ k, 0 < k → k < c u →
      ∃ w : Fin n, w < u ∧ R G u u w ∧ Col w ≠ Col u ∧ c w = k)
    (H2 : ∀ u w : Fin n, w < u → R G u u w → Col w ≠ Col u → c w ≠ c u) :
    ∀ a, 2 ≤ a → ∀ v t : Fin n, v ≤ t → c v = a →
      2 ^ (a / 2 - 1) ≤ (E G Col t v).card ∧ 2 ^ (a / 2 - 1) ≤ (O G Col t v).card := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha v t hvt hcv
  by_cases ha4 : a < 4
  · have hp : 2 ^ (a / 2 - 1) = 1 := by
      have : a / 2 - 1 = 0 := by omega
      rw [this]; rfl
    rw [hp]
    obtain ⟨w, _, hRw, hCw, _⟩ := H1 v 1 (by norm_num) (by omega)
    refine ⟨Finset.card_pos.2 ⟨v, (mem_E G Col).2 ⟨R_refl G hvt, rfl⟩⟩,
      Finset.card_pos.2 ⟨w, (mem_O G Col).2 ⟨R_mono G hvt hRw, hCw⟩⟩⟩
  · push Not at ha4
    obtain ⟨x, hxv, hRx, hCx, hcx⟩ := H1 v (a - 1) (by omega) (by omega)
    obtain ⟨y, hyv, hRy, hCy, hcy⟩ := H1 v (a - 2) (by omega) (by omega)
    obtain ⟨z, hzx, hRz, hCz, hcz⟩ := H1 x (a - 2) (by omega) (by omega)
    have hCzv : Col z = Col v := fin2_ne2 _ _ _ hCz hCx
    have hCyz : Col y ≠ Col z := by rw [hCzv]; exact hCy
    have hyz : y ≠ z := fun h => hCyz (by rw [h])
    set m := max y z with hm
    have hym : y ≤ m := le_max_left _ _
    have hzm : z ≤ m := le_max_right _ _
    have hmt : m ≤ t := max_le (le_trans hyv.le hvt) (le_trans (le_trans hzx.le hxv.le) hvt)
    have hnR : ¬ R G m y z := by
      intro hR
      rcases lt_or_gt_of_ne hyz with h | h
      · have hmz : m = z := max_eq_right h.le
        rw [hmz] at hR
        exact H2 z y h (R_symm G hR) hCyz (by rw [hcy, hcz])
      · have hmy : m = y := max_eq_left h.le
        rw [hmy] at hR
        exact H2 y z h hR (fun e => hCyz e.symm) (by rw [hcy, hcz])
    obtain ⟨hEy, hOy⟩ := ih (a - 2) (by omega) (by omega) y m hym hcy
    obtain ⟨hEz, hOz⟩ := ih (a - 2) (by omega) (by omega) z m hzm hcz
    have hRtvy : R G t v y := R_mono G hvt hRy
    have hRtvz : R G t v z := R_trans G (R_mono G hvt hRx) (R_mono G (le_trans hxv.le hvt) hRz)
    have hpow : 2 ^ ((a - 2) / 2 - 1) + 2 ^ ((a - 2) / 2 - 1) = 2 ^ (a / 2 - 1) := by
      have e : a / 2 - 1 = ((a - 2) / 2 - 1) + 1 := by omega
      rw [e, pow_succ]; ring
    have hdis : ∀ w, R G m y w → R G m z w → False := fun w h1 h2 =>
      hnR (R_trans G h1 (R_symm G h2))
    constructor
    · have hsub : E G Col m z ∪ O G Col m y ⊆ E G Col t v := by
        intro w hw
        rcases Finset.mem_union.1 hw with hw | hw
        · obtain ⟨h1, h2⟩ := (mem_E G Col).1 hw
          exact (mem_E G Col).2 ⟨R_trans G hRtvz (R_mono G hmt h1), by rw [h2, hCzv]⟩
        · obtain ⟨h1, h2⟩ := (mem_O G Col).1 hw
          exact (mem_E G Col).2 ⟨R_trans G hRtvy (R_mono G hmt h1), fin2_ne2 _ _ _ h2 hCy⟩
      have hd : Disjoint (E G Col m z) (O G Col m y) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hdis w ((mem_O G Col).1 h2).1 ((mem_E G Col).1 h1).1
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at this
      omega
    · have hsub : O G Col m z ∪ E G Col m y ⊆ O G Col t v := by
        intro w hw
        rcases Finset.mem_union.1 hw with hw | hw
        · obtain ⟨h1, h2⟩ := (mem_O G Col).1 hw
          exact (mem_O G Col).2 ⟨R_trans G hRtvz (R_mono G hmt h1), by rw [← hCzv]; exact h2⟩
        · obtain ⟨h1, h2⟩ := (mem_E G Col).1 hw
          exact (mem_O G Col).2 ⟨R_trans G hRtvy (R_mono G hmt h1), by rw [h2]; exact hCy⟩
      have hd : Disjoint (O G Col m z) (E G Col m y) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hdis w ((mem_E G Col).1 h2).1 ((mem_O G Col).1 h1).1
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at this
      omega

end Core

theorem nb_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    neighborsAt (h ++ e) i = neighborsAt h i := by
  unfold neighborsAt; rw [List.getD_append _ _ _ _ hi]

theorem co_append_lt (h e : History) (i : ℕ) (hi : i < h.length) :
    colorsAt (h ++ e) i = colorsAt h i := by
  unfold colorsAt; rw [List.getD_append _ _ _ _ hi]

theorem nb_append_self (h : History) (s x : Finset ℕ) :
    neighborsAt (h ++ [(s, x)]) h.length = s := by
  unfold neighborsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem co_append_self (h : History) (s x : Finset ℕ) :
    colorsAt (h ++ [(s, x)]) h.length = x := by
  unfold colorsAt; rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem nb_take (h : History) (k i : ℕ) (hi : i < k) :
    neighborsAt (h.take k) i = neighborsAt h i := by
  unfold neighborsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem co_take (h : History) (k i : ℕ) (hi : i < k) :
    colorsAt (h.take k) i = colorsAt h i := by
  unfold colorsAt
  rcases lt_or_ge i h.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h1]

theorem feed_spec (A : OnlineRule) : ∀ (ss : List (Finset ℕ)) (h0 : History),
    (feed A h0 ss).length = h0.length + ss.length ∧ (feed A h0 ss).take h0.length = h0 ∧
    ∀ k (hk : k < ss.length), (feed A h0 ss).take (h0.length + k + 1) =
      (feed A h0 ss).take (h0.length + k) ++
        [(ss[k], A ((feed A h0 ss).take (h0.length + k)) ss[k])] := by
  intro ss
  induction ss with
  | nil => intro h0; simp [feed]
  | cons s ss ih =>
    intro h0
    obtain ⟨hl, ht, hk⟩ := ih (h0 ++ [(s, A h0 s)])
    have hF : feed A h0 (s :: ss) = feed A (h0 ++ [(s, A h0 s)]) ss := rfl
    rw [hF]
    have hlen1 : (h0 ++ [(s, A h0 s)]).length = h0.length + 1 := by simp
    have ht0 : (feed A (h0 ++ [(s, A h0 s)]) ss).take h0.length = h0 := by
      have := congrArg (List.take h0.length) ht
      rw [List.take_take, hlen1, min_eq_left (by omega)] at this
      rw [this]; simp
    refine ⟨by rw [hl, hlen1]; simp; omega, ht0, ?_⟩
    intro k hk'
    rcases k with _ | k
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [ht0]
      have := ht; rw [hlen1] at this; rw [this]
    · have e1 : h0.length + (k + 1) = (h0 ++ [(s, A h0 s)]).length + k := by rw [hlen1]; omega
      rw [e1]
      simp only [List.getElem_cons_succ]
      exact hk k (by simp at hk'; omega)

section Run

variable (G : SimpleGraph (Fin n))

noncomputable def cc (k : Fin n) : ℕ :=
  cbipColor ((run cbip G).take k.val) (earlierNeighbors G k)

theorem run_len : (run cbip G).length = n := by
  have := (feed_spec cbip (List.ofFn (earlierNeighbors G)) []).1
  unfold run; rw [this]; simp

theorem run_step (k : Fin n) : (run cbip G).take (k.val + 1) =
    (run cbip G).take k.val ++ [(earlierNeighbors G k, cbip ((run cbip G).take k.val) (earlierNeighbors G k))] := by
  have := (feed_spec cbip (List.ofFn (earlierNeighbors G)) []).2.2 k.val (by simp)
  simp only [List.length_nil, Nat.zero_add, List.getElem_ofFn] at this
  unfold run; exact this

theorem run_rec (k : Fin n) : (run cbip G).getD k.val (∅, ∅) =
    (earlierNeighbors G k, cbip ((run cbip G).take k.val) (earlierNeighbors G k)) := by
  have h1 : (run cbip G).getD k.val (∅, ∅) = ((run cbip G).take (k.val + 1)).getD k.val (∅, ∅) := by
    have hk : k.val < (run cbip G).length := by rw [run_len]; exact k.isLt
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have hl : ((run cbip G).take k.val).length = k.val := by
    simp [run_len]
  rw [h1, run_step, List.getD_append_right _ _ _ _ (by omega), hl]; simp

theorem run_nb (k : Fin n) : neighborsAt (run cbip G) k.val = earlierNeighbors G k := by
  unfold neighborsAt; rw [run_rec]

theorem run_co (k : Fin n) : colorsAt (run cbip G) k.val = {cc G k} := by
  unfold colorsAt; rw [run_rec]; rfl

theorem mem_eN (a b : Fin n) (hab : a < b) : a.val ∈ earlierNeighbors G b ↔ G.Adj a b := by
  classical
  unfold earlierNeighbors
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨_, hadj⟩, hw⟩
    have : w = a := Fin.ext hw
    rw [this] at hadj; exact hadj
  · intro hadj; exact ⟨a, ⟨hab, hadj⟩, rfl⟩

noncomputable def hp (u : Fin n) : History :=
  (run cbip G).take u.val ++ [(earlierNeighbors G u, ∅)]

theorem take_len (u : Fin n) : ((run cbip G).take u.val).length = u.val := by
  have := u.isLt
  simp [run_len]

theorem hp_len (u : Fin n) : (hp G u).length = u.val + 1 := by
  unfold hp; rw [List.length_append, take_len]; rfl

theorem hp_le (u : Fin n) (w : Fin (hp G u).length) : w.val ≤ u.val := by
  have := w.isLt; have := hp_len G u; omega

theorem hp_nb (u : Fin n) (m : ℕ) (hm : m ≤ u.val) :
    neighborsAt (hp G u) m = earlierNeighbors G ⟨m, by have := u.isLt; omega⟩ := by
  unfold hp
  rcases lt_or_eq_of_le hm with h | h
  · rw [nb_append_lt _ _ _ (by rw [take_len]; exact h), nb_take _ _ _ h]
    exact run_nb G ⟨m, _⟩
  · have := nb_append_self ((run cbip G).take u.val) (earlierNeighbors G u) ∅
    rw [take_len] at this
    subst h; rw [this]

theorem hp_co_lt (u : Fin n) (m : ℕ) (hm : m < u.val) :
    colorsAt (hp G u) m = {cc G ⟨m, by have := u.isLt; omega⟩} := by
  unfold hp
  rw [co_append_lt _ _ _ (by rw [take_len]; exact hm), co_take _ _ _ hm]
  exact run_co G ⟨m, _⟩

theorem hp_co_self (u : Fin n) : colorsAt (hp G u) u.val = ∅ := by
  unfold hp
  have := co_append_self ((run cbip G).take u.val) (earlierNeighbors G u) ∅
  rw [take_len] at this; exact this

def psi (u : Fin n) : historyGraph (hp G u) →g G.induce {j : Fin n | j ≤ u} where
  toFun w := ⟨⟨w.val, by have := hp_le G u w; have := u.isLt; omega⟩,
    by have := hp_le G u w; show w.val ≤ u.val; omega⟩
  map_rel' := by
    intro w1 w2 hadj
    obtain ⟨hne, hmem⟩ := hadj
    have h1 := hp_le G u w1; have h2 := hp_le G u w2
    show G.Adj _ _
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : w1.val ≠ w2.val) with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, hp_nb G u _ (by omega)] at hmem
      exact (mem_eN G ⟨w1.val, _⟩ ⟨w2.val, _⟩ h).1 hmem
    · rw [min_eq_right h.le, max_eq_left h.le, hp_nb G u _ (by omega)] at hmem
      exact ((mem_eN G ⟨w2.val, _⟩ ⟨w1.val, _⟩ h).1 hmem).symm

def chi (u : Fin n) : G.induce {j : Fin n | j ≤ u} →g historyGraph (hp G u) where
  toFun y := ⟨y.val.val, by rw [hp_len]; have : y.val ≤ u := y.2; have : y.val.val ≤ u.val := this; omega⟩
  map_rel' := by
    intro a b hadj
    have hab : G.Adj a.val b.val := hadj
    have ha : a.val.val ≤ u.val := a.2
    have hb : b.val.val ≤ u.val := b.2
    refine ⟨fun e => G.loopless.irrefl a.val ?_, ?_⟩
    · have : a.val = b.val := Fin.ext (by simpa using congrArg Fin.val e)
      rw [this] at hab ⊢; exact hab
    · show min a.val.val b.val.val ∈ neighborsAt (hp G u) (max a.val.val b.val.val)
      rcases lt_or_gt_of_ne (fun e => G.loopless.irrefl a.val (by rw [Fin.ext e] at hab ⊢; exact hab) :
          a.val.val ≠ b.val.val) with h | h
      · rw [min_eq_left h.le, max_eq_right h.le, hp_nb G u _ hb]
        exact (mem_eN G a.val ⟨b.val.val, _⟩ h).2 hab
      · rw [min_eq_right h.le, max_eq_left h.le, hp_nb G u _ ha]
        exact (mem_eN G b.val ⟨a.val.val, _⟩ h).2 hab.symm

end Run

theorem cbip_spec (h : History) (s : Finset ℕ) :
    0 < cbipColor h s ∧
    (∀ k, 0 < k → k < cbipColor h s → ∃ w : Fin (h ++ [(s, ∅)]).length,
      w ∈ oddSide (historyGraph (h ++ [(s, ∅)])) ⟨h.length, by simp⟩ ∧
      k ∈ colorsAt (h ++ [(s, ∅)]) w.val) ∧
    (∀ w : Fin (h ++ [(s, ∅)]).length,
      w ∈ oddSide (historyGraph (h ++ [(s, ∅)])) ⟨h.length, by simp⟩ →
      cbipColor h s ∉ colorsAt (h ++ [(s, ∅)]) w.val) := by
  classical
  unfold cbipColor
  simp only []
  generalize hY : (Finset.univ.filter (fun u : Fin (h ++ [(s, ∅)]).length =>
    u ∈ oddSide (historyGraph (h ++ [(s, ∅)])) ⟨h.length, by simp⟩)) = Y
  have hYm : ∀ u, u ∈ Y ↔ u ∈ oddSide (historyGraph (h ++ [(s, ∅)])) ⟨h.length, by simp⟩ := by
    intro u; rw [← hY]; simp
  have hne : {c : ℕ | 0 < c ∧ c ∉ colorsOn (h ++ [(s, ∅)]) Y}.Nonempty := by
    refine ⟨(colorsOn (h ++ [(s, ∅)]) Y).sup id + 1, by simp, fun hm => ?_⟩
    have := Finset.le_sup (f := id) hm
    simp only [id] at this; omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, ?_, ?_⟩
  · intro k hk hlt
    have hn := Nat.notMem_of_lt_sInf hlt
    have hk' : k ∈ colorsOn (h ++ [(s, ∅)]) Y := by
      by_contra hh; exact hn ⟨hk, hh⟩
    unfold colorsOn at hk'
    obtain ⟨w, hw, hkw⟩ := Finset.mem_biUnion.1 hk'
    exact ⟨w, (hYm w).1 hw, hkw⟩
  · intro w hw hin
    apply hmem.2
    unfold colorsOn
    exact Finset.mem_biUnion.2 ⟨w, (hYm w).2 hw, hin⟩

section Final

variable (G : SimpleGraph (Fin n)) (Col : G.Coloring (Fin 2))

theorem hp_v (u : Fin n) : ((run cbip G).take u.val).length < (hp G u).length := by
  rw [hp_len, take_len]; omega

theorem odd_to_R (u : Fin n) (w : Fin (hp G u).length)
    (hw : w ∈ oddSide (historyGraph (hp G u)) ⟨((run cbip G).take u.val).length, hp_v G u⟩) :
    R G u u ((psi G u w).val) ∧ Col (psi G u w).val ≠ Col u := by
  obtain ⟨p, hodd⟩ := hw
  have e : psi G u ⟨((run cbip G).take u.val).length, hp_v G u⟩ = ⟨u, le_refl u⟩ :=
    Subtype.ext (Fin.ext (take_len G u))
  let q := (p.map (psi G u)).copy e rfl
  have hl : q.length = p.length := by simp [q]
  have hpar := walk_parity G Col _ q
  refine ⟨⟨le_refl u, (psi G u w).2, ⟨q⟩⟩, fun hc => ?_⟩
  have := hpar.1 hc.symm
  rw [hl] at this
  exact (Nat.not_even_iff_odd.2 hodd) this

theorem R_to_odd (u w : Fin n) (hwu : w < u) (hR : R G u u w) (hC : Col w ≠ Col u) :
    chi G u ⟨w, hwu.le⟩ ∈
      oddSide (historyGraph (hp G u)) ⟨((run cbip G).take u.val).length, hp_v G u⟩ := by
  obtain ⟨hu, hw, ⟨p⟩⟩ := hR
  have e : chi G u ⟨u, hu⟩ = ⟨((run cbip G).take u.val).length, hp_v G u⟩ :=
    Fin.ext (take_len G u).symm
  let q := (p.map (chi G u)).copy e rfl
  have hl : q.length = p.length := by simp [q]
  refine ⟨q, ?_⟩
  rw [hl]
  refine Nat.not_even_iff_odd.1 (fun hev => hC ?_)
  exact ((walk_parity G Col _ p).2 hev).symm

theorem H1 : ∀ u : Fin n, ∀ k, 0 < k → k < cc G u →
    ∃ w : Fin n, w < u ∧ R G u u w ∧ Col w ≠ Col u ∧ cc G w = k := by
  intro u k hk hlt
  obtain ⟨_, h2, _⟩ := cbip_spec ((run cbip G).take u.val) (earlierNeighbors G u)
  obtain ⟨w, hw, hkw⟩ := h2 k hk hlt
  have hwle : w.val ≤ u.val := hp_le G u w
  have hwlt : w.val < u.val := by
    rcases lt_or_eq_of_le hwle with h | h
    · exact h
    · exfalso
      have : colorsAt (hp G u) w.val = ∅ := by rw [h]; exact hp_co_self G u
      unfold hp at this; rw [this] at hkw; simp at hkw
  obtain ⟨hR, hC⟩ := odd_to_R G Col u w hw
  refine ⟨(psi G u w).val, hwlt, hR, hC, ?_⟩
  have : colorsAt (hp G u) w.val = {cc G ⟨w.val, by have := u.isLt; omega⟩} := hp_co_lt G u _ hwlt
  unfold hp at this; rw [this] at hkw
  exact (Finset.mem_singleton.1 hkw).symm

theorem H2 : ∀ u w : Fin n, w < u → R G u u w → Col w ≠ Col u → cc G w ≠ cc G u := by
  intro u w hwu hR hC heq
  obtain ⟨_, _, h3⟩ := cbip_spec ((run cbip G).take u.val) (earlierNeighbors G u)
  have hodd := R_to_odd G Col u w hwu hR hC
  apply h3 _ hodd
  have hc : colorsAt (hp G u) w.val = {cc G w} := hp_co_lt G u w.val hwu
  have hm : cc G u ∈ colorsAt (hp G u) w.val := by rw [hc, heq]; exact Finset.mem_singleton_self _
  exact hm

theorem card_le_even (t i : Fin n) (hit : i ≤ t) :
    (E G Col t i).card ≤ (evenSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard := by
  have hsub : (↑(E G Col t i) : Set (Fin n)) ⊆
      Subtype.val '' evenSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩ := by
    intro w hw
    rw [Finset.mem_coe, mem_E] at hw
    obtain ⟨⟨_, hw', ⟨p⟩⟩, hC⟩ := hw
    exact ⟨⟨w, hw'⟩, ⟨p, (walk_parity G Col _ p).1 hC.symm⟩, rfl⟩
  calc (E G Col t i).card = (↑(E G Col t i) : Set (Fin n)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (Subtype.val '' evenSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = _ := Set.ncard_image_of_injective _ Subtype.val_injective

theorem card_le_odd (t i : Fin n) (hit : i ≤ t) :
    (O G Col t i).card ≤ (oddSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard := by
  have hsub : (↑(O G Col t i) : Set (Fin n)) ⊆
      Subtype.val '' oddSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩ := by
    intro w hw
    rw [Finset.mem_coe, mem_O] at hw
    obtain ⟨⟨_, hw', ⟨p⟩⟩, hC⟩ := hw
    refine ⟨⟨w, hw'⟩, ⟨p, ?_⟩, rfl⟩
    exact Nat.not_even_iff_odd.1 (fun hev => hC ((walk_parity G Col _ p).2 hev).symm)
  calc (O G Col t i).card = (↑(O G Col t i) : Set (Fin n)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (Subtype.val '' oddSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = _ := Set.ncard_image_of_injective _ Subtype.val_injective

end Final

theorem m32_cbip_growth {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Colorable 2)
    (i t : Fin n) (hit : i ≤ t) (a : ℕ) (ha : 2 ≤ a)
    (hcol : a ∈ colorsAt (run cbip G) i.val) :
    2 ^ (a / 2 - 1) ≤
        (evenSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard ∧
      2 ^ (a / 2 - 1) ≤
        (oddSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard := by
  obtain ⟨Col⟩ := hG
  rw [run_co] at hcol
  have hca : cc G i = a := (Finset.mem_singleton.1 hcol).symm
  obtain ⟨hE, hO⟩ := core G Col (cc G) (H1 G Col) (H2 G Col) a ha i t hit hca
  exact ⟨hE.trans (card_le_even G Col t i hit), hO.trans (card_le_odd G Col t i hit)⟩

end OTCX32
end OnlineThreeColorBounds.LowerBound.Supplement

open OnlineThreeColorBounds.LowerBound.Supplement OnlineThreeColorBounds.LowerBound in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Colorable 2)
    (i t : Fin n) (hit : i ≤ t) (a : ℕ) (ha : 2 ≤ a)
    (hcol : a ∈ colorsAt (run cbip G) i.val) :
    2 ^ (a / 2 - 1) ≤
        (evenSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard ∧
      2 ^ (a / 2 - 1) ≤
        (oddSide (G.induce {j : Fin n | j ≤ t}) ⟨i, hit⟩).ncard :=
  OnlineThreeColorBounds.LowerBound.Supplement.OTCX32.m32_cbip_growth G hG i t hit a ha hcol
