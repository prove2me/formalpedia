-- Prove2me | solution 1 for SPGT.S13.lemma_13_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:34.171125+00:00
-- url     : https://prove2.me/submissions/9fe49751-add0-4d49-857d-7fb688a054dc

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_75.hex_84.Def_SPGT_OddPrism
import Definitions.hex_ee.hex_a6.Def_SPGT_S13ELib2
import Theorems.hex_a1.hex_8f.Thm_SPGT_S13_lemma_13_1
import Theorems.hex_b1.hex_c7.Thm_SPGT_S13_lemma_12_5
import Theorems.hex_8a.hex_2e.Thm_StrongPerfectGraph_OddPrism_maximal_staircase_vertex_types
import Theorems.hex_03.hex_f2.Thm_SPGT_Tools_lemma_3_3
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
open StrongPerfectGraph.OddPrism SPGT.S13E
namespace S13E32
variable {V : Type*}
section gen
theorem isHole_append {G : SimpleGraph V} {p q : List V}
    (hp : IsInducedPath G p) (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : StrongPerfectGraph.Main.IsHole G (p ++ q) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), llast_iff hp.2.1, lhead_iff hq.2.1,
        lhead_iff hp.2.1, llast_iff hq.2.1]
      omega) (by omega)
  set c := SPGT.RR.app (fun t => p.getD t d) (p.length - 1) (fun t => q.getD t d) with hcdef
  set m := p.length - 1 + (q.length - 1) + 2 with hm
  have key : StrongPerfectGraph.Main.IsHole G ((List.range m).map c) := by
    unfold StrongPerfectGraph.Main.IsHole
    refine ⟨by simpa using hh.four, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (List.nodup_range)
      intro x hx y hy hxy
      exact hh.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
    · intro i j
      have hi := i.2
      have hj := j.2
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      rw [hh.adj i j hi hj, SPGT.RR.succ_mod_eq' hi, SPGT.RR.succ_mod_eq' hj]
      split_ifs <;> omega
  have e : (List.range m).map c = p ++ q := by
    apply List.ext_getElem (by simp [hm]; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < p.length
    · rw [hcdef, SPGT.RR.app_le (by omega), SPGT.RR.getD_eq_getElem' d hi,
        List.getElem_append_left hi]
    · simp only [List.length_append] at h2
      rw [hcdef, SPGT.RR.app_gt (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
  rw [← e]; exact key
theorem rs_take {G : SimpleGraph V} {A C B : Set V} {xs : List V}
    (h : SPGT.IsRightSequence G A C B xs) (n : ℕ) : SPGT.IsRightSequence G A C B (xs.take n) := by
  obtain ⟨hnd, hB, h2, h3⟩ := h
  refine ⟨hnd.sublist (List.take_sublist _ _), fun x hx => hB x (List.mem_of_mem_take hx), ?_, ?_⟩
  · intro i x hx hA
    rw [List.getElem?_take] at hx
    split_ifs at hx with hin
    obtain ⟨h0, y, hlt, hy, hn⟩ := h2 i x hx hA
    exact ⟨h0, y, hlt, by rw [List.getElem?_take, if_pos (by omega)]; exact hy, hn⟩
  · intro i x hx hA
    rw [List.getElem?_take] at hx
    split_ifs at hx with hin
    obtain ⟨R, r, hR, hr, hl, h0, y, hlt, hy, hn⟩ := h3 i x hx hA
    exact ⟨R, r, hR, hr, hl, h0, y, hlt, by rw [List.getElem?_take, if_pos (by omega)]; exact hy, hn⟩
theorem walk_up {H : SimpleGraph V} {L Q : List V} (hL : IsInducedPath H L)
    (hQ : IsInducedPath H Q) (hin : ∀ v ∈ Q, v ∈ L) {k : ℕ} (h0 : L[k]? = Q[0]?)
    (h1 : L[k + 1]? = Q[1]?) : ∀ i, i < Q.length → L[k + i]? = Q[i]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro hi
  match i, IH with
  | 0, _ => simpa using h0
  | 1, _ => exact h1
  | j + 2, IH =>
    obtain ⟨v, hv⟩ : ∃ v, Q[j + 2]? = some v := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨u, hu⟩ : ∃ u, Q[j + 1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨t, ht⟩ : ∃ t, Q[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨iv, -, hiv⟩ := mem_getElem? (hin v (List.mem_of_getElem? hv))
    have hadj : H.Adj u v := by rw [isInducedPath_adj_iff hQ hu hv]; left; rfl
    have hu' : L[k + (j + 1)]? = some u := by rw [IH (j + 1) (by omega) (by omega)]; exact hu
    have ht' : L[k + j]? = some t := by rw [IH j (by omega) (by omega)]; exact ht
    rcases (isInducedPath_adj_iff hL hu' hiv).mp hadj with h | h
    · rw [hv, ← hiv]; congr 1
    · have e : iv = k + j := by omega
      subst e
      have := Option.some.inj (hiv.symm.trans ht')
      subst this
      have := nodup_idx hQ.2.1 hv ht; omega
theorem subpath_aux {H : SimpleGraph V} {L Q : List V} (hL : IsInducedPath H L)
    (hQ : IsInducedPath H Q) (hin : ∀ v ∈ Q, v ∈ L) {k : ℕ} (h0 : L[k]? = Q[0]?)
    (h1 : L[k + 1]? = Q[1]?) (hQ2 : 2 ≤ Q.length) {u w : V} (hu : L[0]? = some u)
    (hw : L[L.length - 1]? = some w) (huQ : u ∈ Q) (hwQ : w ∈ Q) : Q = L := by
  have hwk := walk_up hL hQ hin h0 h1
  obtain ⟨iu, hiu, hiuQ⟩ := mem_getElem? huQ
  obtain ⟨iw, hiw, hiwQ⟩ := mem_getElem? hwQ
  have e1 := hwk iu hiu; rw [hiuQ] at e1
  have k0 : k + iu = 0 := nodup_idx hL.2.1 e1 hu
  have e2 := hwk iw hiw; rw [hiwQ] at e2
  have k1 : k + iw = L.length - 1 := nodup_idx hL.2.1 e2 hw
  have e3 := hwk (Q.length - 1) (by omega)
  have hl : Q.length - 1 < L.length - k := by
    have : (Q[Q.length - 1]?).isSome := by simp; omega
    rw [← e3] at this
    simp at this; omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < Q.length
  · have := hwk i hi; rw [← this]; congr 1; omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem subpath_ends {H : SimpleGraph V} {L Q : List V} (hL : IsInducedPath H L)
    (hQ : IsInducedPath H Q) (hin : ∀ v ∈ Q, v ∈ L) (hL2 : 2 ≤ L.length) {u w : V}
    (hu : L.head? = some u) (hw : L.getLast? = some w) (huQ : u ∈ Q) (hwQ : w ∈ Q) :
    Q = L ∨ Q = L.reverse := by
  have hu0 : L[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hu
  have hwl : L[L.length - 1]? = some w := by rw [← List.getLast?_eq_getElem?]; exact hw
  have huw : u ≠ w := by
    intro he; subst he; have := nodup_idx hL.2.1 hu0 hwl; omega
  have hQ2 : 2 ≤ Q.length := by
    by_contra hc
    obtain ⟨i1, h1, hi1⟩ := mem_getElem? huQ
    obtain ⟨i2, h2, hi2⟩ := mem_getElem? hwQ
    have : i1 = i2 := by omega
    subst this; exact huw (Option.some.inj (hi1.symm.trans hi2))
  obtain ⟨q0, hq0⟩ : ∃ q0, Q[0]? = some q0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨q1, hq1⟩ : ∃ q1, Q[1]? = some q1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨k, hk, hkL⟩ := mem_getElem? (hin q0 (List.mem_of_getElem? hq0))
  obtain ⟨j, hj, hjL⟩ := mem_getElem? (hin q1 (List.mem_of_getElem? hq1))
  have hadj : H.Adj q0 q1 := by rw [isInducedPath_adj_iff hQ hq0 hq1]; left; rfl
  rcases (isInducedPath_adj_iff hL hkL hjL).mp hadj with h | h
  · left
    exact subpath_aux hL hQ hin (k := k) (by rw [hkL, hq0]) (by rw [h, hjL, hq1]) hQ2 hu0 hwl
      huQ hwQ
  · right
    have hLr := lp_reverse hL
    have hrev : ∀ i, i < L.length → L.reverse[i]? = L[L.length - 1 - i]? := fun i hi =>
      List.getElem?_reverse hi
    refine subpath_aux hLr hQ (fun v hv => List.mem_reverse.mpr (hin v hv))
      (k := L.length - 1 - k) (by rw [hrev _ (by omega), hq0, ← hkL]; congr 1; omega)
      (by rw [hrev _ (by omega), hq1, ← hjL]; congr 1; omega) hQ2 (u := w) (w := u)
      (by rw [hrev 0 (by omega)]; simpa using hwl)
      (by rw [List.length_reverse, hrev _ (by omega)]; rw [← hu0]; congr 1; omega) hwQ huQ
theorem earliest_unique {G : SimpleGraph V} {xs : List V} {b : ℕ} {v : V} {h h' : ℕ}
    (he : SPGT.IsEarliestNonnbr G xs b v h) (he' : SPGT.IsEarliestNonnbr G xs b v h') : h = h' := by
  obtain ⟨y1, hy1, hn1⟩ := he.2.1
  obtain ⟨y2, hy2, hn2⟩ := he'.2.1
  have := earliest_le he hy2 hn2
  have := earliest_le he' hy1 hn1
  omega
theorem even_of_odd_pred {n : ℕ} (h : Odd (n - 1)) (h2 : 1 ≤ n) : Even n := by
  obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
theorem traj_facts {G : SimpleGraph V} {A C B : Set V} {xs ws : List V} {v : V} {h : ℕ}
    (hxs : SPGT.IsRightSequence G A C B xs) (ht : SPGT.IsTrajectory G A xs v ws)
    (he : SPGT.IsEarliestNonnbr G xs xs.length v h) :
    (∃ w1, ws.head? = some w1 ∧ xs[h]? = some w1 ∧ ¬ G.Adj v w1) ∧
    (∀ u ∈ ws, ∃ s, s ≤ h ∧ xs[s]? = some u) ∧
    SPGT.IsMemberTrajectory G A xs ws ∧ IsInducedPath Gᶜ (v :: ws) := by
  obtain ⟨hv, hA, h0, w₁, hE, hxw₁, hhd, hm⟩ := ht
  have e := earliest_unique hE he
  subst e
  refine ⟨⟨w₁, hhd, hxw₁, ?_⟩, ?_, hm, traj_antipath hxs.1 ⟨hv, hA, h0, w₁, hE, hxw₁, hhd, hm⟩⟩
  · obtain ⟨y, hy, hn⟩ := hE.2.1
    rw [hxw₁] at hy; cases hy; exact hn
  · intro u hu
    obtain ⟨s, -, hs⟩ := mem_getElem? (hm.2.1 u hu)
    exact ⟨s, traj_birth_ge hxs.1 ⟨hv, hA, h0, w₁, hE, hxw₁, hhd, hm⟩ he hu hs, hs⟩
end gen
structure Ctx (G : SimpleGraph V) (A C B : Set V) (r₀ : List V) (a₀ b₀ : V) (xs : List V)
    (t : ℕ) : Prop where
  berge : IsBerge G
  hK4 : ¬ AppearsIn K4 G
  prism : ¬ ContainsEvenPrism G
  one : ¬ HasOneBreaker G
  two : ¬ HasTwoBreaker G
  hK : IsStronglyMaximalStaircase G A C B r₀
  ha₀ : r₀.head? = some a₀
  hb₀ : r₀.getLast? = some b₀
  hxs : SPGT.IsRightSequence G A C B xs
  hlen : xs.length = t + 1
  hbirth : SPGT.IsEarliestNonnbr G xs xs.length a₀ t
  IH : ∀ (r : List V) (a : V), IsStronglyMaximalStaircase G A C B r → r.head? = some a →
    ∀ x ∈ xs.take t, G.Adj x a
section ctx
variable {G : SimpleGraph V} {A C B : Set V} {r₀ : List V} {a₀ b₀ : V} {xs : List V} {t : ℕ}
theorem Ctx.S (D : Ctx G A C B r₀ a₀ b₀ xs t) : IsStepConnected G A C B := D.hK.1.1.1
theorem Ctx.ban (D : Ctx G A C B r₀ a₀ b₀ xs t) : IsBanister G A C B r₀ := D.hK.1.1.2.1
theorem Ctx.len (D : Ctx G A C B r₀ a₀ b₀ xs t) : 3 ≤ r₀.length - 1 := D.hK.1.1.2.2
theorem Ctx.Ane (D : Ctx G A C B r₀ a₀ b₀ xs t) : A.Nonempty := D.S.1.2.2.2.1
theorem Ctx.Bne (D : Ctx G A C B r₀ a₀ b₀ xs t) : B.Nonempty := D.S.1.2.2.2.2.1
theorem Ctx.a0L (D : Ctx G A C B r₀ a₀ b₀ xs t) : IsLeftStar G A C B a₀ :=
  (banister_ends D.ban D.ha₀ D.hb₀).1
theorem Ctx.b0R (D : Ctx G A C B r₀ a₀ b₀ xs t) : IsRightStar G A C B b₀ :=
  (banister_ends D.ban D.ha₀ D.hb₀).2.1
theorem Ctx.r0S (D : Ctx G A C B r₀ a₀ b₀ xs t) :
    ∀ x ∈ r₀, ∀ s ∈ A ∪ B ∪ C, G.Adj x s ↔ (x = a₀ ∧ s ∈ A) ∨ (x = b₀ ∧ s ∈ B) :=
  ban_S D.Ane D.ban D.ha₀ D.hb₀
theorem Ctx.r0even [Fintype V] [DecidableEq V] (D : Ctx G A C B r₀ a₀ b₀ xs t) :
    Even r₀.length :=
  even_of_odd_pred (banister_rung_odd G D.berge D.prism A C B D.S r₀ D.ban).2 (by have := D.len; omega)
theorem Ctx.rungeven [Fintype V] [DecidableEq V] (D : Ctx G A C B r₀ a₀ b₀ xs t) {R : List V}
    (hR : IsRung G A C B R) : Even R.length :=
  even_of_odd_pred ((banister_rung_odd G D.berge D.prism A C B D.S r₀ D.ban).1 R hR)
    (by have := rung_len D.S hR; omega)
theorem Ctx.baneven [Fintype V] [DecidableEq V] (D : Ctx G A C B r₀ a₀ b₀ xs t) {R : List V}
    (hR : IsBanister G A C B R) : Even R.length := by
  have := (banister_rung_odd G D.berge D.prism A C B D.S R hR).2
  have hne : R ≠ [] := hR.1.1
  have : 1 ≤ R.length := List.length_pos_iff.mpr hne
  exact even_of_odd_pred (banister_rung_odd G D.berge D.prism A C B D.S R hR).2 this
theorem Ctx.xsB (D : Ctx G A C B r₀ a₀ b₀ xs t) : ∀ x ∈ xs, ∀ b ∈ B, G.Adj x b := D.hxs.2.1
theorem Ctx.xsS (D : Ctx G A C B r₀ a₀ b₀ xs t) : ∀ x ∈ xs, x ∉ A ∪ B ∪ C :=
  fun x hx => Bcomplete_notin D.S (D.xsB x hx)
theorem Ctx.a0xs (D : Ctx G A C B r₀ a₀ b₀ xs t) : a₀ ∉ xs := by
  intro h
  obtain ⟨b, hb⟩ := D.Bne
  exact D.a0L.2.2 b (Or.inl hb) (D.xsB a₀ h b hb)
theorem Ctx.xt (D : Ctx G A C B r₀ a₀ b₀ xs t) : ∃ xt, xs[t]? = some xt ∧ ¬ G.Adj a₀ xt :=
  D.hbirth.2.1
theorem Ctx.early (D : Ctx G A C B r₀ a₀ b₀ xs t) :
    ∀ j < t, ∀ y, xs[j]? = some y → G.Adj a₀ y := D.hbirth.2.2
theorem Ctx.xs_r0 (D : Ctx G A C B r₀ a₀ b₀ xs t) : ∀ x ∈ xs, x ∈ r₀ → x = b₀ := by
  intro x hx hxr
  obtain ⟨b, hb⟩ := D.Bne
  rcases (D.r0S x hxr b (by simp [hb])).mp (D.xsB x hx b hb) with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact absurd hb (Set.disjoint_left.mp D.S.1.1 h1)
  · exact h1
theorem Ctx.r00 (D : Ctx G A C B r₀ a₀ b₀ xs t) : r₀[0]? = some a₀ := by
  rw [← List.head?_eq_getElem?]; exact D.ha₀
theorem Ctx.r0l (D : Ctx G A C B r₀ a₀ b₀ xs t) : r₀[r₀.length - 1]? = some b₀ := by
  rw [← List.getLast?_eq_getElem?]; exact D.hb₀
theorem Ctx.a0b0 (D : Ctx G A C B r₀ a₀ b₀ xs t) : ¬ G.Adj a₀ b₀ := by
  rw [isInducedPath_adj_iff D.ban.1 D.r00 D.r0l]; have := D.len; omega
theorem Ctx.ab (D : Ctx G A C B r₀ a₀ b₀ xs t) : a₀ ≠ b₀ :=
  leftStar_ne_rightStar D.Ane D.a0L D.b0R
theorem Ctx.rung (D : Ctx G A C B r₀ a₀ b₀ xs t) {a : V} (ha : a ∈ A) :
    ∃ R1 b1, IsRung G A C B R1 ∧ R1.head? = some a ∧ R1.getLast? = some b1 ∧ b1 ∈ B := by
  obtain ⟨R1, R2, hst, ha1⟩ := step_at_A D.S ha
  obtain ⟨a1, b1, a2, b2, ha1', hb1, -, -, -, hb1B, -, -⟩ := step_ends hst
  exact ⟨R1, b1, hst.1, ha1, hb1, hb1B⟩
theorem Ctx.adj_a0 (D : Ctx G A C B r₀ a₀ b₀ xs t) {s : ℕ} {y : V} (hs : xs[s]? = some y)
    (hst : s < t) : G.Adj y a₀ := (D.early s hst y hs).symm
end ctx
structure One (G : SimpleGraph V) (A C B : Set V) (r₀ : List V) (a₀ b₀ : V) (xs : List V)
    (t : ℕ) (w1 r : V) (R : List V) : Prop where
  D : Ctx G A C B r₀ a₀ b₀ xs t
  hna : ¬ G.Adj a₀ w1
  hw1r0 : ∀ x ∈ r₀, G.Adj x w1 ↔ x = b₀
  hw1xs : w1 ∈ xs
  hR : IsBanister G A C B R
  hr : R.head? = some r
  hl : R.getLast? = some w1
  sep : ∀ x ∈ r₀, x ≠ a₀ → ∀ y ∈ R, y ≠ w1 → x ≠ y ∧ ¬ G.Adj x y
  hra : r ≠ a₀
section one
variable {G : SimpleGraph V} {A C B : Set V} {r₀ : List V} {a₀ b₀ : V} {xs : List V} {t : ℕ}
  {w1 r : V} {R : List V}
theorem One.RS (O : One G A C B r₀ a₀ b₀ xs t w1 r R) :
    ∀ y ∈ R, ∀ s ∈ A ∪ B ∪ C, G.Adj y s ↔ (y = r ∧ s ∈ A) ∨ (y = w1 ∧ s ∈ B) :=
  ban_S O.D.Ane O.hR O.hr O.hl
theorem One.RnS (O : One G A C B r₀ a₀ b₀ xs t w1 r R) : ∀ y ∈ R, y ∉ A ∪ B ∪ C := O.hR.2.1
theorem One.w1r0 (O : One G A C B r₀ a₀ b₀ xs t w1 r R) : w1 ∉ r₀ := by
  intro h
  have := O.D.xs_r0 w1 O.hw1xs h
  subst this
  exact G.irrefl ((O.hw1r0 _ h).mpr rfl)
theorem One.a0R (O : One G A C B r₀ a₀ b₀ xs t w1 r R) : a₀ ∉ R := by
  intro h
  obtain ⟨a, ha⟩ := O.D.Ane
  rcases (O.RS a₀ h a (by simp [ha])).mp (O.D.a0L.2.1 a ha) with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact O.hra h1.symm
  · exact Set.disjoint_left.mp O.D.S.1.1 ha h1
theorem One.disj (O : One G A C B r₀ a₀ b₀ xs t w1 r R) : ∀ x ∈ r₀, x ∉ R := by
  intro x hx hxR
  by_cases hxa : x = a₀
  · subst hxa; exact O.a0R hxR
  by_cases hxw : x = w1
  · subst hxw; exact O.w1r0 hx
  exact (O.sep x hx hxa x hxR hxw).1 rfl
theorem One.cross (O : One G A C B r₀ a₀ b₀ xs t w1 r R) :
    ∀ x ∈ r₀, ∀ y ∈ R, G.Adj x y ↔ (x = a₀ ∧ G.Adj a₀ y) ∨ (x = b₀ ∧ y = w1) := by
  intro x hx y hy
  by_cases hxa : x = a₀
  · subst hxa
    exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (fun h => h.2)
      (fun h => absurd h.1 O.D.ab)⟩
  by_cases hyw : y = w1
  · subst hyw
    rw [O.hw1r0 x hx]
    exact ⟨fun h => Or.inr ⟨h, rfl⟩, fun h => h.elim (fun h => absurd h.1 hxa) (fun h => h.1)⟩
  · refine iff_of_false (O.sep x hx hxa y hy hyw).2 ?_
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact hxa h1
    · exact hyw h1
theorem hole_par {G : SimpleGraph V} (hB : IsBerge G) {p q : List V}
    (hp : IsInducedPath G p) (hq : IsInducedPath G q) {p0 pk q0 ql : V} (hp0 : p.head? = some p0)
    (hpk : p.getLast? = some pk) (hq0 : q.head? = some q0) (hql : q.getLast? = some ql)
    (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (x = pk ∧ y = q0) ∨ (x = p0 ∧ y = ql))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) :=
  hole_even3 hB.1 hp hq hp0 hpk hq0 hql hd hc h4
theorem One.nbr [Fintype V] [DecidableEq V] (O : One G A C B r₀ a₀ b₀ xs t w1 r R) :
    ∃ u ∈ R, G.Adj a₀ u := by
  by_contra hno
  push Not at hno
  have D := O.D
  obtain ⟨a1, ha1⟩ := D.Ane
  have ha1S : a1 ∈ A ∪ B ∪ C := by simp [ha1]
  have ha1r0 : a1 ∉ r₀ := fun h => D.ban.2.1 a1 h ha1S
  have hp : IsInducedPath G (a1 :: r₀) := by
    refine lp_cons D.ban.1 ha1r0 (fun x hx => ?_)
    rw [G.adj_comm, D.r0S x hx a1 ha1S, D.ha₀]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨-, h1⟩)
      · rfl
      · exact absurd h1 (Set.disjoint_left.mp D.S.1.1 ha1)
    · intro h1; exact Or.inl ⟨(Option.some.inj h1).symm, ha1⟩
  have hq := lp_reverse O.hR.1
  have he := hole_par D.berge hp hq (p0 := a1) (pk := b₀) (q0 := w1) (ql := r) rfl
    (by rw [List.getLast?_cons, D.hb₀]; rfl) (by rw [List.head?_reverse]; exact O.hl)
    (by rw [List.getLast?_reverse]; exact O.hr)
    (by
      intro x hx hxq
      rw [List.mem_reverse] at hxq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact O.RnS x hxq ha1S
      · exact O.disj x hx hxq)
    (by
      intro x hx y hy
      rw [List.mem_reverse] at hy
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [G.adj_comm, O.RS y hy x ha1S]
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact Or.inr ⟨rfl, h1⟩
          · exact absurd h1 (Set.disjoint_left.mp D.S.1.1 ha1)
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd (h1 ▸ ha1S) D.b0R.1
          · exact Or.inl ⟨h1, ha1⟩
      · rw [O.cross x hx y hy]
        constructor
        · rintro (⟨-, h1⟩ | h1)
          · exact absurd h1 (hno y hy)
          · exact Or.inl h1
        · rintro (h1 | ⟨h1, -⟩)
          · exact Or.inr h1
          · exact absurd hx (h1 ▸ ha1r0))
    (by simp; have := D.len; omega)
  have e1 := D.r0even
  have e2 := D.baneven O.hR
  simp only [List.length_cons, List.length_reverse] at he
  obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2; obtain ⟨k3, hk3⟩ := he
  omega
theorem One.only [Fintype V] [DecidableEq V] (O : One G A C B r₀ a₀ b₀ xs t w1 r R) :
    ∀ u ∈ R, G.Adj a₀ u → u = r := by
  intro u0 hu0 hadj0
  by_contra hur
  have D := O.D
  have hRnd := O.hR.1.2.1
  have hR0 : R[0]? = some r := by rw [← List.head?_eq_getElem?]; exact O.hr
  have hRl : R[R.length - 1]? = some w1 := by rw [← List.getLast?_eq_getElem?]; exact O.hl
  obtain ⟨iu, u, hiu, hau, hlast⟩ := exists_last (L := R) (G.Adj a₀) ⟨u0, hu0, hadj0⟩
  obtain ⟨j0, -, hj0⟩ := mem_getElem? hu0
  have hj0' : j0 ≠ 0 := by
    intro h; subst h; exact hur (Option.some.inj (hj0.symm.trans hR0))
  have hiu1 : 1 ≤ iu := by
    by_contra hc
    exact hlast j0 (by omega) u0 hj0 hadj0
  have hiuR := (List.getElem?_eq_some_iff.mp hiu).1
  have hiul : iu < R.length - 1 := by
    have : iu ≠ R.length - 1 := by
      intro he; subst he
      have := Option.some.inj (hiu.symm.trans hRl); subst this
      exact O.hna hau
    omega
  set T := R.drop iu with hT
  have hTp : IsInducedPath G T := lp_drop O.hR.1 hiuR
  have hTh : T.head? = some u := drop_head hiu
  have hTl : T.getLast? = some w1 := drop_last hiuR O.hl
  have hTR : ∀ y ∈ T, y ∈ R := fun y hy => List.mem_of_mem_drop hy
  have hTlen : 2 ≤ T.length := by rw [hT, List.length_drop]; omega
  have hTr : ∀ y ∈ T, y ≠ r := by
    intro y hy he; subst he
    obtain ⟨j, hj, hjy⟩ := mem_drop_idx hy
    have := nodup_idx hRnd hjy hR0; omega
  have hTa : ∀ y ∈ T, G.Adj a₀ y ↔ y = u := by
    intro y hy
    obtain ⟨j, hj, hjy⟩ := mem_drop_idx hy
    constructor
    · intro h
      by_contra hne
      have hj' : iu < j := by
        rcases Nat.lt_or_eq_of_le hj with h1 | h1
        · exact h1
        · subst h1; exact absurd (Option.some.inj (hiu.symm.trans hjy)) (Ne.symm hne)
      exact hlast j hj' y hjy h
    · rintro rfl; exact hau
  have e1 := D.r0even
  have h1 := hole_par D.berge D.ban.1 (lp_reverse hTp) (p0 := a₀) (pk := b₀) (q0 := w1) (ql := u)
    D.ha₀ D.hb₀ (by rw [List.head?_reverse]; exact hTl) (by rw [List.getLast?_reverse]; exact hTh)
    (fun x hx hxq => O.disj x hx (hTR x (List.mem_reverse.mp hxq)))
    (by
      intro x hx y hy
      have hyT := List.mem_reverse.mp hy
      rw [O.cross x hx y (hTR y hyT), hTa y hyT]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩)
    (by simp; have := D.len; omega)
  obtain ⟨a1, ha1⟩ := D.Ane
  obtain ⟨R1, b1, hR1, ha1', hb1, hb1B⟩ := D.rung ha1
  have hR1S : ∀ x ∈ R1, x ∈ A ∪ B ∪ C := fun x hx => rung_mem hR1 hx
  have hHL := rung_head_last D.S.1.1 D.S.1.2.1 D.S.1.2.2.1 hR1 ha1' hb1
  have ha0R1 : a₀ ∉ R1 := fun h => D.a0L.1 (hR1S a₀ h)
  have hp2 : IsInducedPath G (a₀ :: R1) := by
    refine lp_cons hR1.1 ha0R1 (fun x hx => ?_)
    rw [ha1']
    constructor
    · intro h
      have hxA : x ∈ A := by
        by_contra hxA
        have : x ∈ B ∪ C := by
          rcases hR1S x hx with (h2 | h2) | h2
          · exact absurd h2 hxA
          · exact Or.inl h2
          · exact Or.inr h2
        exact D.a0L.2.2 x this h
      rw [(hHL.1 x hx).mp hxA]
    · intro h; rw [Option.some.inj h] at ha1; exact D.a0L.2.1 x ha1
  have e2 := D.rungeven hR1
  have h2 := hole_par D.berge hp2 (lp_reverse hTp) (p0 := a₀) (pk := b1) (q0 := w1) (ql := u)
    rfl (by rw [List.getLast?_cons, hb1]; rfl) (by rw [List.head?_reverse]; exact hTl)
    (by rw [List.getLast?_reverse]; exact hTh)
    (by
      intro x hx hxq
      have hxT := List.mem_reverse.mp hxq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact O.a0R (hTR x hxT)
      · exact O.RnS x (hTR x hxT) (hR1S x hx))
    (by
      intro x hx y hy
      have hyT := List.mem_reverse.mp hy
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hTa y hyT]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd (h1 ▸ (by simp [hb1B] : b1 ∈ A ∪ B ∪ C)) D.a0L.1
          · exact h1
      · rw [G.adj_comm, O.RS y (hTR y hyT) x (hR1S x hx)]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
          · exact absurd h1 (hTr y hyT)
          · exact Or.inl ⟨(hHL.2 x hx).mp h2, h1⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · exact Or.inr ⟨h2, h1 ▸ hb1B⟩
          · exact absurd (h1 ▸ hR1S x hx) D.a0L.1)
    (by simp; have := rung_len D.S hR1; omega)
  simp only [List.length_cons, List.length_reverse] at h1 h2
  obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2; obtain ⟨k3, hk3⟩ := h1; obtain ⟨k4, hk4⟩ := h2
  omega
theorem One.final [Fintype V] [DecidableEq V] (O : One G A C B r₀ a₀ b₀ xs t w1 r R) : False := by
  have D := O.D
  obtain ⟨u, huR, hau⟩ := O.nbr
  have hur := O.only u huR hau
  subst hur
  have hS' := extend_banister D.S O.hR O.hr O.hl
  have hrw : u ≠ w1 := by
    obtain ⟨hL, hRs, -⟩ := banister_ends O.hR O.hr O.hl
    exact leftStar_ne_rightStar D.Ane hL hRs
  have hmem : ∀ z, z ∈ A ∪ {u} ∪ (B ∪ {w1}) ∪ (C ∪ {v | v ∈ R ∧ v ≠ u ∧ v ≠ w1}) →
      z ∈ A ∪ B ∪ C ∨ z ∈ R := by
    intro z hz
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hz
    rcases hz with ((h | h) | (h | h)) | (h | h)
    · exact Or.inl (by simp [h])
    · exact Or.inr (h ▸ List.mem_of_mem_head? O.hr)
    · exact Or.inl (by simp [h])
    · exact Or.inr (h ▸ List.mem_of_getLast? O.hl)
    · exact Or.inl (by simp [h])
    · exact Or.inr h.1
  have hout : ∀ x ∈ r₀, x ∉ A ∪ {u} ∪ (B ∪ {w1}) ∪ (C ∪ {v | v ∈ R ∧ v ≠ u ∧ v ≠ w1}) := by
    intro x hx hm
    rcases hmem x hm with h | h
    · exact D.ban.2.1 x hx h
    · exact O.disj x hx h
  have hint0 := (banister_ends D.ban D.ha₀ D.hb₀).2.2
  have hban' : IsBanister G (A ∪ {u}) (C ∪ {v | v ∈ R ∧ v ≠ u ∧ v ≠ w1}) (B ∪ {w1}) r₀ := by
    refine ⟨D.ban.1, hout, a₀, b₀, D.ha₀, D.hb₀, ⟨hout a₀ (List.mem_of_mem_head? D.ha₀), ?_, ?_⟩,
      ⟨hout b₀ (List.mem_of_getLast? D.hb₀), ?_, ?_⟩, ?_⟩
    · intro a ha
      rcases ha with ha | ha
      · exact D.a0L.2.1 a ha
      · rw [Set.mem_singleton_iff.mp ha]; exact hau
    · intro x hx
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hx
      rcases hx with (h | h) | (h | ⟨h1, h2, -⟩)
      · exact D.a0L.2.2 x (Or.inl h)
      · rw [h]; exact O.hna
      · exact D.a0L.2.2 x (Or.inr h)
      · exact fun h => h2 (O.only x h1 h)
    · intro b hb
      rcases hb with hb | hb
      · exact D.b0R.2.1 b hb
      · rw [Set.mem_singleton_iff.mp hb]; exact (O.hw1r0 b₀ (List.mem_of_getLast? D.hb₀)).mpr rfl
    · intro x hx
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hx
      have hb0r := List.mem_of_getLast? D.hb₀
      rcases hx with (h | h) | (h | ⟨h1, -, h3⟩)
      · exact D.b0R.2.2 x (Or.inl h)
      · rw [h]; exact (O.sep b₀ hb0r D.ab.symm u (List.mem_of_mem_head? O.hr) hrw).2
      · exact D.b0R.2.2 x (Or.inr h)
      · exact (O.sep b₀ hb0r D.ab.symm x h1 h3).2
    · intro x hx hxa hxb s hs
      rcases hmem s hs with h | h
      · exact hint0 x hx hxa hxb s h
      · by_cases hsw : s = w1
        · rw [hsw, O.hw1r0 x hx]; exact hxb
        · exact (O.sep x hx hxa s h hsw).2
  exact max_contra D.hK.1 ⟨hS', hban', D.len⟩ (fun z hz => Or.inl hz) (fun z hz => Or.inl hz)
    (fun z hz => Or.inl hz) (x := w1) (by simp) (D.xsS w1 O.hw1xs)
end one
section c1
variable {G : SimpleGraph V} {A C B : Set V} {r₀ : List V} {a₀ b₀ : V} {xs : List V} {t : ℕ}
theorem mk_ld {G : SimpleGraph V} {A C B : Set V} {r : List V} {b₀ x : V} (h1 : x ∉ A ∪ B ∪ C)
    (h2 : x ∉ r) (hA : ∀ a ∈ A, G.Adj x a) (hb : G.Adj x b₀) : IsLeftDiagonal G A C B r b₀ x :=
  ⟨h1, h2, fun y hy => by
    rcases hy with hy | hy
    · exact hA y hy
    · rw [Set.mem_singleton_iff.mp hy]; exact hb⟩
theorem mk_rd {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ x : V} (h1 : x ∉ A ∪ B ∪ C)
    (h2 : x ∉ r) (hB : ∀ b ∈ B, G.Adj x b) (ha : G.Adj x a₀) : IsRightDiagonal G A C B r a₀ x :=
  ⟨h1, h2, fun y hy => by
    rcases hy with hy | hy
    · exact hB y hy
    · rw [Set.mem_singleton_iff.mp hy]; exact ha⟩
theorem Ctx.claim1 [Fintype V] [DecidableEq V] (D : Ctx G A C B r₀ a₀ b₀ xs t)
    (hopt0 : SPGT.IsOptimalBanister G A C B xs b₀ r₀) : False := by
  obtain ⟨xt, hxt, hnxt⟩ := D.xt
  have hxtm : xt ∈ xs := List.mem_of_getElem? hxt
  obtain ⟨ws, hws⟩ := traj_exists D.hxs D.a0xs D.a0L.2.1 ⟨xt, hxtm, hnxt⟩
  obtain ⟨⟨w1, hw1, hxw1, -⟩, hidx, hmt, hAP⟩ := traj_facts D.hxs hws D.hbirth
  have e := Option.some.inj (hxt.symm.trans hxw1)
  subst e
  have h131 := SPGT.S13.lemma_13_1 G D.berge D.hK4 D.prism D.one D.two A C B r₀ D.hK xs D.hxs
    b₀ D.b0R r₀ hopt0 a₀ D.ha₀ ws hws
  obtain ⟨-, hb | ⟨hl2, -⟩⟩ := h131
  swap
  · have := D.len; omega
  have hb0r : b₀ ∈ r₀ := List.mem_of_getLast? D.hb₀
  have hb0ws : ∀ w ∈ ws, G.Adj w b₀ := fun w hw => ((hb b₀ hb0r).mpr rfl w hw).symm
  have hwsS : ∀ w ∈ ws, w ∉ A ∪ B ∪ C := fun w hw => D.xsS w (hmt.2.1 w hw)
  have hwsr0 : ∀ w ∈ ws, w ∉ r₀ := by
    intro w hw hwr
    have := D.xs_r0 w (hmt.2.1 w hw) hwr
    subst this
    exact G.irrefl (hb0ws w hw)
  have hwsnd : ws.Nodup := (List.nodup_cons.mp hAP.2.1).2
  have hwa0 : ∀ w ∈ ws, w ≠ xt → G.Adj w a₀ := by
    intro w hw hne
    obtain ⟨s, hs, hsw⟩ := hidx w hw
    have : s ≠ t := by intro h; subst h; exact hne (Option.some.inj (hsw.symm.trans hxt))
    exact D.adj_a0 hsw (by omega)
  obtain ⟨wn, hwn⟩ : ∃ wn, ws.getLast? = some wn := by
    cases h : ws.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hmt.1
    | some w => exact ⟨w, rfl⟩
  have hwnA := hmt.2.2.1 wn hwn
  have hwsA := mtraj_Acomplete hmt hwn
  obtain ⟨-, -, a', h', ha', he', hno⟩ := hopt0
  rw [D.ha₀] at ha'; have := Option.some.inj ha'; subst this
  have := earliest_unique D.hbirth he'; subst this
  by_cases hn1 : ws.length = 1
  · 
    have hws1 : ws = [xt] := by
      match ws, hn1, hw1 with
      | [x], _, hx => simp at hx; rw [hx]
    subst hws1
    have hwn' : wn = xt := by simp at hwn; exact hwn.symm
    subst hwn'
    have hw1r0 : ∀ x ∈ r₀, G.Adj x wn ↔ x = b₀ := by
      intro x hx; rw [← hb x hx]; simp
    have hwB : ∀ b ∈ B, G.Adj wn b := D.xsB wn hxtm
    have h121 := maximal_staircase_vertex_types G D.berge D.hK4 D.prism D.one A C B r₀ a₀ b₀
      D.hK.1 D.ha₀ D.hb₀ wn (D.xsS wn hxtm) (hwsr0 wn (by simp))
    obtain ⟨hcls, hmin, hmaj⟩ := h121
    have hRS : IsRightStar G A C B wn := by
      obtain ⟨a2, ha2, hna2⟩ := hwnA
      rcases hcls with ⟨hm, -, -⟩ | ⟨-, hM, -⟩ | ⟨-, -, hs⟩
      · exact ((hmin hm).2).resolve_right (fun h => h hwB)
      · exfalso
        rcases hmaj hM with hl | hr | hc
        · exact hna2 (hl.2.2 a2 (Or.inl ha2))
        · exact hnxt (hr.2.2 a₀ (Or.inr rfl)).symm
        · exact hna2 (hc.2.2.1 a2 (Or.inl ha2))
      · rcases hs with ⟨hls, -⟩ | ⟨hrs, -⟩
        · exfalso; obtain ⟨b, hb'⟩ := D.Bne; exact hls.2.2 b (Or.inl hb') (hwB b hb')
        · exact hrs
    obtain ⟨R, r, hR, hr, hl, h'', y, hlt, hy, hny⟩ :=
      D.hxs.2.2.2 t wn hxt (fun a ha => hRS.2.2 a (Or.inl ha))
    have sep := banister_sep D.Ane hno D.ban D.ha₀ D.hb₀ hR hr hl hlt hy hny
    have hra : r ≠ a₀ := by
      rintro rfl; exact hny (D.early h'' hlt y hy)
    exact One.final ⟨D, hnxt, hw1r0, hxtm, hR, hr, hl, sep, hra⟩
  · 
    have hlen2 : 2 ≤ ws.length := by
      have : ws.length ≠ 0 := fun h => hmt.1 (List.length_eq_zero_iff.mp h)
      omega
    have hq : IsInducedPath Gᶜ ws := by
      have := lp_drop hAP (t := 1) (by simp; omega)
      simpa using this
    have hws0 : ws[0]? = some xt := by rw [← List.head?_eq_getElem?]; exact hw1
    have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
    have hxwn : xt ≠ wn := by
      intro he; subst he; have := nodup_idx hwsnd hws0 hwsl; omega
    have hxtm' : xt ∈ ws := List.mem_of_mem_head? hw1
    have hwnm : wn ∈ ws := List.mem_of_getLast? hwn
    have h125 := SPGT.S13.lemma_12_5 G D.berge D.hK4 D.prism D.one D.two A C B r₀ a₀ b₀ D.hK
      D.ha₀ D.hb₀ ws hq xt wn hw1 hwn
      (by
        intro i x hi0 hil hx
        have hxw := List.mem_of_getElem? hx
        have hx1 : x ≠ xt := by intro he; subst he; have := nodup_idx hwsnd hx hws0; omega
        have hxn : x ≠ wn := by intro he; subst he; have := nodup_idx hwsnd hx hwsl; omega
        exact ⟨mk_ld (hwsS x hxw) (hwsr0 x hxw) (hwsA x hxw hxn) (hb0ws x hxw),
          mk_rd (hwsS x hxw) (hwsr0 x hxw) (D.xsB x (hmt.2.1 x hxw)) (hwa0 x hxw hx1)⟩)
      ⟨mk_ld (hwsS xt hxtm') (hwsr0 xt hxtm') (hwsA xt hxtm' hxwn) (hb0ws xt hxtm'),
        fun h => hnxt (h.2.2 a₀ (Or.inr rfl)).symm⟩
      ⟨mk_rd (hwsS wn hwnm) (hwsr0 wn hwnm) (D.xsB wn (hmt.2.1 wn hwnm))
        (hwa0 wn hwnm hxwn.symm), fun h => by
          obtain ⟨a2, ha2, hna2⟩ := hwnA; exact hna2 (h.2.2 a2 (Or.inl ha2))⟩
    obtain ⟨b, hb'⟩ := D.Bne
    exact h125.1.2.2 b (Or.inl hb') (D.xsB xt hxtm b hb')
end c1
theorem last_cons {l : List V} {x y : V} (hl : l.getLast? = some y) :
    (x :: l).getLast? = some y := by
  rw [List.getLast?_cons, hl]; rfl
structure Two (G : SimpleGraph V) (A C B : Set V) (r₀ : List V) (a₀ b₀ : V) (xs : List V)
    (t : ℕ) (r : V) (h' : ℕ) (ws : List V) : Prop where
  D : Ctx G A C B r₀ a₀ b₀ xs t
  hopt : SPGT.IsOptimalBanister G A C B xs b₀ [r, b₀]
  he : SPGT.IsEarliestNonnbr G xs xs.length r h'
  hlt : h' < t
  hws : SPGT.IsTrajectory G A xs r ws
section c2
variable {G : SimpleGraph V} {A C B : Set V} {r₀ : List V} {a₀ b₀ : V} {xs : List V} {t : ℕ}
theorem Ctx.getTwo [Fintype V] [DecidableEq V] (D : Ctx G A C B r₀ a₀ b₀ xs t) :
    ∃ r h' ws, Two G A C B r₀ a₀ b₀ xs t r h' ws := by
  have hnopt : ∃ (R' : List V) (a' : V) (h' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
      R'.getLast? = some b₀ ∧ SPGT.IsEarliestNonnbr G xs xs.length a' h' ∧ h' < t := by
    by_contra hno
    exact D.claim1 ⟨D.ban, D.hb₀, a₀, t, D.ha₀, D.hbirth, hno⟩
  obtain ⟨R', a', h1, hR', ha', hb', he', hlt1⟩ := hnopt
  obtain ⟨y, hy, hny⟩ := he'.2.1
  obtain ⟨R, r, h', hopt, hr, he, hle⟩ := exists_optimal hR' ha' hb' hy hny
  have hlt : h' < t := by omega
  have hRlen : R.length = 2 := by
    by_contra hne
    have hev := D.baneven hopt.1
    have h2 := ban_len D.Ane hopt.1 hr hopt.2.1
    have h4 : 3 ≤ R.length - 1 := by obtain ⟨k, hk⟩ := hev; omega
    have hK' : IsStronglyMaximalStaircase G A C B R :=
      ⟨⟨⟨D.S, hopt.1, h4⟩, D.hK.1.2⟩, D.hK.2⟩
    obtain ⟨z, hz, hnz⟩ := he.2.1
    exact hnz ((D.IH R r hK' hr z (by
      rw [List.mem_iff_getElem?]; exact ⟨h', by rw [List.getElem?_take, if_pos hlt]; exact hz⟩)).symm)
  have hR2 : R = [r, b₀] := by
    match R, hRlen, hr, hopt.2.1 with
    | [x, y], _, hx, hy => simp at hx hy; rw [hx, hy]
  subst hR2
  have hrL := (banister_ends hopt.1 hr hopt.2.1).1
  have hrxs : r ∉ xs := by
    intro h
    obtain ⟨b, hb⟩ := D.Bne
    exact hrL.2.2 b (Or.inl hb) (D.xsB r h b hb)
  obtain ⟨z, hz, hnz⟩ := he.2.1
  obtain ⟨ws, hws⟩ := traj_exists D.hxs hrxs hrL.2.1 ⟨z, List.mem_of_getElem? hz, hnz⟩
  exact ⟨r, h', ws, D, hopt, he, hlt, hws⟩
variable {r : V} {h' : ℕ} {ws : List V}
theorem Two.rL (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : IsLeftStar G A C B r :=
  (banister_ends T.hopt.1 rfl T.hopt.2.1).1
theorem Two.rb (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : G.Adj r b₀ := by
  rw [isInducedPath_adj_iff T.hopt.1.1 (i := 0) (j := 1) rfl rfl]; left; rfl
theorem Two.ra0 (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : r ≠ a₀ := by
  rintro rfl
  have := earliest_unique T.he T.D.hbirth; have := T.hlt; omega
theorem Two.rr0 (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : r ∉ r₀ := fun h =>
  T.ra0 (banister_mem_Acomplete T.D.ban T.D.ha₀ T.D.Ane h T.rL.2.1)
theorem Two.tf (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    (∃ w1, ws.head? = some w1 ∧ xs[h']? = some w1 ∧ ¬ G.Adj r w1) ∧
    (∀ u ∈ ws, ∃ s, s ≤ h' ∧ xs[s]? = some u) ∧
    SPGT.IsMemberTrajectory G A xs ws ∧ IsInducedPath Gᶜ (r :: ws) :=
  traj_facts T.D.hxs T.hws T.he
theorem Two.mt (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : SPGT.IsMemberTrajectory G A xs ws :=
  T.tf.2.2.1
theorem Two.AP (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : IsInducedPath Gᶜ (r :: ws) :=
  T.tf.2.2.2
theorem Two.wsnd (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ws.Nodup :=
  (List.nodup_cons.mp T.AP.2.1).2
theorem Two.rws (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : r ∉ ws :=
  (List.nodup_cons.mp T.AP.2.1).1
theorem Two.wsxs (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ∀ w ∈ ws, w ∈ xs := T.mt.2.1
theorem Two.wsB (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ∀ w ∈ ws, ∀ b ∈ B, G.Adj w b :=
  fun w hw => T.D.xsB w (T.wsxs w hw)
theorem Two.wsS (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ∀ w ∈ ws, w ∉ A ∪ B ∪ C :=
  fun w hw => T.D.xsS w (T.wsxs w hw)
theorem Two.wsa0 (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ∀ w ∈ ws, G.Adj w a₀ := by
  intro w hw
  obtain ⟨s, hs, hsw⟩ := T.tf.2.1 w hw
  exact T.D.adj_a0 hsw (by have := T.hlt; omega)
theorem Two.wsr0 (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : ∀ w ∈ ws, w ∉ r₀ := by
  intro w hw hwr
  have := T.D.xs_r0 w (T.wsxs w hw) hwr
  subst this
  exact T.D.a0b0 (T.wsa0 w hw).symm
theorem Two.wn (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    ∃ wn, ws.getLast? = some wn ∧ ∃ a ∈ A, ¬ G.Adj wn a := by
  cases h : ws.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) T.mt.1
  | some w => exact ⟨w, rfl, T.mt.2.2.1 w h⟩
theorem Two.h131 [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    Odd ws.length ∧ ((∀ x ∈ [r, b₀], (∀ w ∈ ws, G.Adj x w) ↔ x = b₀) ∨
      ([r, b₀].length = 2 ∧ ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < ws.length ∧
        IsInducedPath Gᶜ (r :: ws.take m ++ [b₀]))) :=
  SPGT.S13.lemma_13_1 G T.D.berge T.D.hK4 T.D.prism T.D.one T.D.two A C B r₀ T.D.hK xs T.D.hxs
    b₀ T.D.b0R [r, b₀] T.hopt r rfl ws T.hws
theorem Two.nodd [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : Odd ws.length := T.h131.1
theorem Two.bW [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    ∀ w ∈ ws, G.Adj b₀ w := by
  have D := T.D
  rcases T.h131.2 with hb | ⟨-, m, hm, hm1, hmn, hP⟩
  · exact (hb b₀ (by simp)).mpr rfl
  exfalso
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have hwsA := mtraj_Acomplete T.mt hwn
  have hq : IsInducedPath Gᶜ (r :: ws.take m) := by
    have := isInducedPath_take T.AP (n := m + 1) (by omega)
    simpa using this
  obtain ⟨wm, hwm⟩ : ∃ wm, ws[m - 1]? = some wm := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hwmm : wm ∈ ws := List.mem_of_getElem? hwm
  have hqk : (r :: ws.take m).getLast? = some wm := by
    apply last_cons
    have := take_last hwm
    rwa [show m - 1 + 1 = m by omega] at this
  have hPi : ∀ (i : ℕ) (x : V), (r :: ws.take m)[i]? = some x → (r :: ws.take m ++ [b₀])[i]? = some x := by
    intro i x hx
    have hil := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.getElem?_append_left hil]; exact hx
  have hqlen : (r :: ws.take m).length = m + 1 := by simp; omega
  have hPb : (r :: ws.take m ++ [b₀])[m + 1]? = some b₀ := by
    rw [List.getElem?_append_right (by omega), hqlen]; simp
  have hbws : b₀ ∉ ws := fun h => T.wsr0 b₀ h (List.mem_of_getLast? D.hb₀)
  have hqb : ∀ (i : ℕ) (x : V), (r :: ws.take m)[i]? = some x → x ≠ r →
      (Gᶜ.Adj x b₀ ↔ i = m) := by
    intro i x hx hxr
    have hil := (List.getElem?_eq_some_iff.mp hx).1
    simp at hil
    rw [isInducedPath_adj_iff hP (hPi i x hx) hPb]; omega
  have hwmq : (r :: ws.take m)[m]? = some wm := by
    simp only [List.getElem?_cons]
    rw [if_neg (by omega), List.getElem?_take, if_pos (by omega)]; exact hwm
  have h125 := SPGT.S13.lemma_12_5 G D.berge D.hK4 D.prism D.one D.two A C B r₀ a₀ b₀ D.hK
    D.ha₀ D.hb₀ (r :: ws.take m) hq r wm rfl hqk
    (by
      intro i x hi0 hil hx
      have hxw : x ∈ ws := by
        have := List.mem_of_getElem? hx
        rcases List.mem_cons.mp this with h | h
        · subst h
          have := nodup_idx hq.2.1 hx (i := i) (j := 0) rfl; omega
        · exact List.mem_of_mem_take h
      have hxr : x ≠ r := fun h => T.rws (h ▸ hxw)
      have hxn : x ≠ wn := by
        intro he; subst he
        rw [hqlen] at hil
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [List.getElem?_cons_succ, List.getElem?_take, if_pos (by omega)] at hx
        have := nodup_idx T.wsnd hx hwsl; omega
      have hxb : G.Adj x b₀ := by
        by_contra hn
        have := (hqb i x hx hxr).mp (cadj.mpr ⟨fun h => hbws (h ▸ hxw), hn⟩)
        simp at hil; omega
      exact ⟨mk_ld (T.wsS x hxw) (T.wsr0 x hxw) (hwsA x hxw hxn) hxb,
        mk_rd (T.wsS x hxw) (T.wsr0 x hxw) (T.wsB x hxw) (T.wsa0 x hxw)⟩)
    ⟨mk_ld T.rL.1 T.rr0 T.rL.2.1 T.rb, fun h => by
      obtain ⟨b, hb⟩ := D.Bne; exact T.rL.2.2 b (Or.inl hb) (h.2.2 b (Or.inl hb))⟩
    ⟨mk_rd (T.wsS wm hwmm) (T.wsr0 wm hwmm) (T.wsB wm hwmm) (T.wsa0 wm hwmm), fun h => by
      have := (hqb m wm hwmq (fun he => T.rws (he ▸ hwmm))).mpr rfl
      exact (cadj.mp this).2 (h.2.2 b₀ (Or.inr rfl))⟩
  obtain ⟨a, ha⟩ := D.Ane
  have hwmn : wm ≠ wn := by
    intro he; subst he; have := nodup_idx T.wsnd hwm hwsl; omega
  exact h125.2.2.2 a (Or.inl ha) (hwsA wm hwmm hwmn a ha)
theorem Two.a0ws (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : a₀ ∉ ws :=
  fun h => T.D.a0xs (T.wsxs a₀ h)
theorem Two.a0r [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    G.Adj a₀ r := by
  by_contra hn
  have D := T.D
  obtain ⟨wn, hwn, a1, ha1, hna1⟩ := T.wn
  have hwsA := mtraj_Acomplete T.mt hwn
  have hbW := T.bW
  have ha1S : a1 ∈ A ∪ B ∪ C := by simp [ha1]
  have ha1L : a1 ∉ r :: ws := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact T.rL.1 (h ▸ ha1S)
    · exact T.wsS a1 h ha1S
  have hp : IsInducedPath Gᶜ (r :: ws ++ [a1]) := by
    refine lp_snoc T.AP ha1L (fun x hx => ?_)
    rw [last_cons hwn, cadj]
    rcases List.mem_cons.mp hx with rfl | hxw
    · refine iff_of_false (fun h => h.2 (T.rL.2.1 a1 ha1)) ?_
      intro h; exact T.rws (Option.some.inj h ▸ List.mem_of_getLast? hwn)
    · by_cases hxn : x = wn
      · subst hxn
        exact iff_of_true ⟨fun h => T.wsS x hxw (h ▸ ha1S), hna1⟩ rfl
      · refine iff_of_false (fun h => h.2 (hwsA x hxw hxn a1 ha1)) ?_
        intro h; exact hxn (Option.some.inj h).symm
  have hq : IsInducedPath Gᶜ [b₀, a₀] := ip2 (cadj.mpr ⟨D.ab.symm, fun h => D.a0b0 h.symm⟩)
  have he := hole_par (berge_compl D.berge) hp hq (p0 := r) (pk := a1) (q0 := b₀) (ql := a₀) rfl
    List.getLast?_concat rfl rfl
    (by
      intro x hx hxq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hxq with rfl | rfl
      · rcases hx with h | h | h
        · exact T.rr0 (h ▸ List.mem_of_getLast? D.hb₀)
        · exact T.wsr0 x h (List.mem_of_getLast? D.hb₀)
        · exact D.b0R.1 (h ▸ ha1S)
      · rcases hx with h | h | h
        · exact T.ra0 h.symm
        · exact T.a0ws h
        · exact D.a0L.1 (h ▸ ha1S))
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rw [cadj]
      rcases hy with rfl | rfl
      · rcases hx with rfl | h | rfl
        · refine iff_of_false (fun h => h.2 T.rb) ?_
          rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact T.rL.1 (h1 ▸ ha1S)
          · exact D.ab h1.symm
        · refine iff_of_false (fun h1 => h1.2 (hbW x h).symm) ?_
          rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact ha1L (h1 ▸ List.mem_cons_of_mem _ h)
          · exact D.ab h1.symm
        · exact iff_of_true ⟨fun h => D.b0R.1 (h ▸ ha1S), fun h => D.b0R.2.2 x (Or.inl ha1) h.symm⟩
            (Or.inl ⟨rfl, rfl⟩)
      · rcases hx with rfl | h | rfl
        · exact iff_of_true ⟨T.ra0, fun h => hn h.symm⟩ (Or.inr ⟨rfl, rfl⟩)
        · refine iff_of_false (fun h1 => h1.2 (T.wsa0 x h)) ?_
          rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact ha1L (h1 ▸ List.mem_cons_of_mem _ h)
          · exact T.rws (h1 ▸ h)
        · refine iff_of_false (fun h1 => h1.2 (D.a0L.2.1 x ha1).symm) ?_
          rintro (⟨-, h1⟩ | ⟨h1, -⟩)
          · exact D.ab h1
          · exact ha1L (h1 ▸ List.mem_cons_self))
    (by simp)
  have ho := T.nodd
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at he
  obtain ⟨k, hk⟩ := ho; obtain ⟨k', hk'⟩ := he
  omega
theorem Two.wnRS [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) {wn : V}
    (hwn : ws.getLast? = some wn) : IsRightStar G A C B wn := by
  have D := T.D
  have hwsA := mtraj_Acomplete T.mt hwn
  have hwnm : wn ∈ ws := List.mem_of_getLast? hwn
  have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have h125 := SPGT.S13.lemma_12_5 G D.berge D.hK4 D.prism D.one D.two A C B r₀ a₀ b₀ D.hK
    D.ha₀ D.hb₀ (r :: ws) T.AP r wn rfl (last_cons hwn)
    (by
      intro i x hi0 hil hx
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.getElem?_cons_succ] at hx
      have hxw := List.mem_of_getElem? hx
      have hxn : x ≠ wn := by
        intro he; subst he; have := nodup_idx T.wsnd hx hwsl; simp at hil; omega
      exact ⟨mk_ld (T.wsS x hxw) (T.wsr0 x hxw) (hwsA x hxw hxn) (T.bW x hxw).symm,
        mk_rd (T.wsS x hxw) (T.wsr0 x hxw) (T.wsB x hxw) (T.wsa0 x hxw)⟩)
    ⟨mk_ld T.rL.1 T.rr0 T.rL.2.1 T.rb, fun h => by
      obtain ⟨b, hb⟩ := D.Bne; exact T.rL.2.2 b (Or.inl hb) (h.2.2 b (Or.inl hb))⟩
    ⟨mk_rd (T.wsS wn hwnm) (T.wsr0 wn hwnm) (T.wsB wn hwnm) (T.wsa0 wn hwnm), fun h => by
      obtain ⟨a, ha, hna⟩ := T.mt.2.2.1 wn hwn; exact hna (h.2.2 a (Or.inl ha))⟩
  exact h125.2
theorem Ctx.ext_rung (D : Ctx G A C B r₀ a₀ b₀ xs t) {R1 : List V} {a1 b1 : V}
    (hR1 : IsRung G A C B R1) (ha1 : R1.head? = some a1) (hb1 : R1.getLast? = some b1)
    (ha1A : a1 ∈ A) (hb1B : b1 ∈ B) : IsInducedPath G (a₀ :: R1 ++ [b₀]) := by
  have hR1S : ∀ x ∈ R1, x ∈ A ∪ B ∪ C := fun x hx => rung_mem hR1 hx
  have hHL := rung_head_last D.S.1.1 D.S.1.2.1 D.S.1.2.2.1 hR1 ha1 hb1
  have ha0R1 : a₀ ∉ R1 := fun h => D.a0L.1 (hR1S a₀ h)
  have hp2 : IsInducedPath G (a₀ :: R1) := by
    refine lp_cons hR1.1 ha0R1 (fun x hx => ?_)
    rw [ha1]
    constructor
    · intro h
      have hxA : x ∈ A := by
        by_contra hxA
        have : x ∈ B ∪ C := by
          rcases hR1S x hx with (h2 | h2) | h2
          · exact absurd h2 hxA
          · exact Or.inl h2
          · exact Or.inr h2
        exact D.a0L.2.2 x this h
      rw [(hHL.1 x hx).mp hxA]
    · intro h; rw [Option.some.inj h] at ha1A; exact D.a0L.2.1 x ha1A
  refine lp_snoc hp2 ?_ (fun x hx => ?_)
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact D.ab h.symm
    · exact D.b0R.1 (hR1S b₀ h)
  · rw [last_cons hb1]
    rcases List.mem_cons.mp hx with rfl | hx
    · refine iff_of_false D.a0b0 ?_
      intro h; exact D.a0L.1 (Option.some.inj h ▸ (by simp [hb1B]))
    · constructor
      · intro h
        have hxB : x ∈ B := by
          by_contra hxB
          have : x ∈ A ∪ C := by
            rcases hR1S x hx with (h2 | h2) | h2
            · exact Or.inl h2
            · exact absurd h2 hxB
            · exact Or.inr h2
          exact D.b0R.2.2 x this h.symm
        rw [(hHL.2 x hx).mp hxB]
      · intro h; rw [Option.some.inj h] at hb1B; exact (D.b0R.2.1 x hb1B).symm
theorem Two.c4 [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    ∀ v ∈ r₀, v ≠ a₀ → v ≠ b₀ → ¬ (G.Adj v r ∧ ∀ w ∈ ws, G.Adj v w) := by
  classical
  rintro v hv hva hvb ⟨hvr, hvW⟩
  have D := T.D
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwnR := T.wnRS hwn
  obtain ⟨a1, ha1⟩ := D.Ane
  obtain ⟨R1, b1, hR1, ha1', hb1, hb1B⟩ := D.rung ha1
  have hR1S : ∀ x ∈ R1, x ∈ A ∪ B ∪ C := fun x hx => rung_mem hR1 hx
  have hP := D.ext_rung hR1 ha1' hb1 ha1 hb1B
  set X : Finset V := (r :: ws).toFinset with hX
  have hXm : ∀ x, x ∈ X ↔ x = r ∨ x ∈ ws := by
    intro x; rw [hX, List.mem_toFinset, List.mem_cons]
  have hXc : (Gᶜ.induce (X : Set V)).Connected := lp_finset_connected T.AP
  have hXS : ∀ x ∈ X, x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases (hXm x).mp hx with rfl | h
    · exact T.rL.1
    · exact T.wsS x h
  have hPlen : (a₀ :: R1 ++ [b₀]).length = R1.length + 2 := by simp
  have hR1l := rung_len D.S hR1
  have hPmem : ∀ (i : ℕ) (u : V), (a₀ :: R1 ++ [b₀])[i]? = some u → 0 < i →
      i + 1 < (a₀ :: R1 ++ [b₀]).length → u ∈ R1 := by
    intro i u hu hi0 hil
    have hm := List.mem_of_getElem? hu
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hm
    rcases hm with h | h | h
    · rw [h] at hu; have := nodup_idx hP.2.1 hu (j := 0) rfl; omega
    · exact h
    · rw [h] at hu
      have h2 : (a₀ :: R1 ++ [b₀])[(a₀ :: R1 ++ [b₀]).length - 1]? = some b₀ := by
        rw [← List.getLast?_eq_getElem?]; exact List.getLast?_concat
      have := nodup_idx hP.2.1 hu h2; omega
  obtain ⟨i, u, hi0, hil, hiu, hvu⟩ := cor21_lists D.berge hXc hP
    (by rw [hPlen]; obtain ⟨k, hk⟩ := D.rungeven hR1; exact ⟨k + 1, by omega⟩)
    (by
      intro x hx hxX
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | h | rfl
      · rcases (hXm x).mp hxX with h | h
        · exact T.ra0 h.symm
        · exact T.a0ws h
      · exact hXS x hxX (hR1S x h)
      · rcases (hXm x).mp hxX with h | h
        · exact T.rr0 (h ▸ List.mem_of_getLast? D.hb₀)
        · exact T.wsr0 x h (List.mem_of_getLast? D.hb₀))
    rfl List.getLast?_concat
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | h
      · exact T.a0r
      · exact (T.wsa0 x h).symm)
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | h
      · exact T.rb.symm
      · exact T.bW x h)
    (by
      intro j u w hu hw hcu hcw
      have hjl := (List.getElem?_eq_some_iff.mp hw).1
      have key : ∀ z ∈ R1, (∀ x ∈ X, G.Adj z x) → False := by
        intro z hz hzX
        have hzr := hzX r ((hXm r).mpr (Or.inl rfl))
        have hzw := hzX wn ((hXm wn).mpr (Or.inr (List.mem_of_getLast? hwn)))
        have hzA : z ∈ A := by
          by_contra hzA
          have : z ∈ B ∪ C := by
            rcases hR1S z hz with (h2 | h2) | h2
            · exact absurd h2 hzA
            · exact Or.inl h2
            · exact Or.inr h2
          exact T.rL.2.2 z this hzr.symm
        exact hwnR.2.2 z (Or.inl hzA) hzw.symm
      by_cases hj0 : j = 0
      · subst hj0
        exact key w (hPmem 1 w hw (by omega) (by rw [hPlen]; omega)) hcw
      · exact key u (hPmem j u hu (by omega) (by omega)) hcu)
    (v := v)
    (by
      intro h
      rcases (hXm v).mp h with h | h
      · exact T.rr0 (h ▸ hv)
      · exact T.wsr0 v h hv)
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | h
      · exact hvr
      · exact hvW x h)
  have huR1 := hPmem i u hiu hi0 hil
  exact (banister_ends D.ban D.ha₀ D.hb₀).2.2 v hv hva hvb u (hR1S u huR1) hvu
theorem Two.Cempty [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws)
    (hn3 : 3 ≤ ws.length) : C = ∅ := by
  classical
  have D := T.D
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwnR := T.wnRS hwn
  have hwsA := mtraj_Acomplete T.mt hwn
  obtain ⟨R1, R2, hst, hcR1⟩ := step_through D.S (v := c) (by simp [hc])
  obtain ⟨a1, b1, -, -, ha1, hb1, -, -, ha1A, hb1B, -, -⟩ := step_ends hst
  have hR1 := hst.1
  have hR1S : ∀ x ∈ R1, x ∈ A ∪ B ∪ C := fun x hx => rung_mem hR1 hx
  have hHL := rung_head_last D.S.1.1 D.S.1.2.1 D.S.1.2.2.1 hR1 ha1 hb1
  have hR1nd := hR1.1.2.1
  have hR10 : R1[0]? = some a1 := by rw [← List.head?_eq_getElem?]; exact ha1
  have hR1l : R1[R1.length - 1]? = some b1 := by rw [← List.getLast?_eq_getElem?]; exact hb1
  have hR1len : 4 ≤ R1.length := by
    obtain ⟨ic, -, hic⟩ := mem_getElem? hcR1
    have hic0 : ic ≠ 0 := by
      intro h; subst h
      have := Option.some.inj (hic.symm.trans hR10); subst this
      exact Set.disjoint_left.mp D.S.1.2.1 ha1A hc
    have hicl : ic ≠ R1.length - 1 := by
      intro h; subst h
      have := Option.some.inj (hic.symm.trans hR1l); subst this
      exact Set.disjoint_left.mp D.S.1.2.2.1 hb1B hc
    have := (List.getElem?_eq_some_iff.mp hic).1
    obtain ⟨k, hk⟩ := D.rungeven hR1
    omega
  have hq : IsInducedPath G (R1 ++ [b₀]) := by
    have := D.ext_rung hR1 ha1 hb1 ha1A hb1B
    have h2 := lp_drop this (t := 1) (by simp)
    simpa using h2
  have hrq : r ∉ R1 ++ [b₀] := by
    intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact T.rL.1 (hR1S r h)
    · exact T.rr0 (h ▸ List.mem_of_getLast? D.hb₀)
  have hhole := isHole_append (lp_single G r) hq (by simpa using hrq)
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only [List.getLast?_singleton, List.head?_singleton, Option.some.injEq, true_and]
      rw [List.head?_append, ha1, List.getLast?_concat]
      simp only [Option.some_or, Option.some.injEq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | rfl
      · constructor
        · intro h
          have hyA : y ∈ A := by
            by_contra hyA
            have : y ∈ B ∪ C := by
              rcases hR1S y hy with (h2 | h2) | h2
              · exact absurd h2 hyA
              · exact Or.inl h2
              · exact Or.inr h2
            exact T.rL.2.2 y this h
          exact Or.inl ((hHL.1 y hy).mp hyA).symm
        · rintro (h | h)
          · rw [← h]; exact T.rL.2.1 a1 ha1A
          · exact absurd (h ▸ hR1S y hy) D.b0R.1
      · exact iff_of_true T.rb (Or.inr rfl))
    (by simp; omega)
  have hC0 : ([r] ++ (R1 ++ [b₀]))[0]? = some r := rfl
  have hC1 : ([r] ++ (R1 ++ [b₀]))[1]? = some a1 := by
    simp only [List.singleton_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by omega)]; exact hR10
  have hQ : IsInducedPath Gᶜ (r :: (ws ++ [a1])) := by
    have hL : a1 ∉ r :: ws := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact T.rL.1 (h ▸ (by simp [ha1A]))
      · exact T.wsS a1 h (by simp [ha1A])
    have := lp_snoc T.AP hL (fun x hx => by
      rw [last_cons hwn, cadj]
      rcases List.mem_cons.mp hx with rfl | hxw
      · refine iff_of_false (fun h => h.2 (T.rL.2.1 a1 ha1A)) ?_
        intro h; exact T.rws (Option.some.inj h ▸ List.mem_of_getLast? hwn)
      · by_cases hxn : x = wn
        · subst hxn
          exact iff_of_true ⟨fun h => hL (h ▸ List.mem_cons_of_mem _ hxw),
            hwnR.2.2 a1 (Or.inl ha1A)⟩ rfl
        · refine iff_of_false (fun h => h.2 (hwsA x hxw hxn a1 ha1A)) ?_
          intro h; exact hxn (Option.some.inj h).symm)
    simpa using this
  have h33 := SPGT.Tools.lemma_3_3 G D.berge ([r] ++ (R1 ++ [b₀])) ws hhole (by simp; omega)
    r a1 hC0 hC1 hQ T.nodd hn3 a₀
    (by
      intro v hv
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact T.a0r
      · exact (T.wsa0 v hv).symm
      · exact D.a0L.2.1 v ha1A)
    (by
      intro i v hi hv
      have hvm := List.mem_of_getElem? hv
      simp only [List.singleton_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hvm
      rcases hvm with rfl | hvm | rfl
      · have := nodup_idx hhole.2.1 hv hC0; omega
      · intro h
        have hvA : v ∈ A := by
          by_contra hvA
          have : v ∈ B ∪ C := by
            rcases hR1S v hvm with (h2 | h2) | h2
            · exact absurd h2 hvA
            · exact Or.inl h2
            · exact Or.inr h2
          exact D.a0L.2.2 v this h
        have := (hHL.1 v hvm).mp hvA; subst this
        have := nodup_idx hhole.2.1 hv hC1; omega
      · exact D.a0b0)
  have hb0in : b₀ ∈ {v | (∃ i, 2 ≤ i ∧ ([r] ++ (R1 ++ [b₀]))[i]? = some v) ∧
      ((∀ q ∈ ws.dropLast, G.Adj v q) ∨ (∀ q ∈ ws.tail, G.Adj v q))} := by
    refine ⟨⟨R1.length + 1, by omega, ?_⟩, Or.inl fun q hq => T.bW q (List.mem_of_mem_dropLast hq)⟩
    simp only [List.singleton_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]; simp
  have hb1in : b1 ∈ {v | (∃ i, 2 ≤ i ∧ ([r] ++ (R1 ++ [b₀]))[i]? = some v) ∧
      ((∀ q ∈ ws.dropLast, G.Adj v q) ∨ (∀ q ∈ ws.tail, G.Adj v q))} := by
    refine ⟨⟨R1.length, by omega, ?_⟩, Or.inl fun q hq =>
      (T.wsB q (List.mem_of_mem_dropLast hq) b1 hb1B).symm⟩
    obtain ⟨j, hj⟩ : ∃ j, R1.length = j + 1 := ⟨R1.length - 1, by omega⟩
    simp only [List.singleton_append]
    rw [hj, List.getElem?_cons_succ, List.getElem?_append_left (by omega), ← hR1l]
    congr 1; omega
  have := h33.1 hb0in hb1in
  exact D.b0R.1 (this ▸ (by simp [hb1B]))
theorem Ctx.inner (D : Ctx G A C B r₀ a₀ b₀ xs t) {u : V} (hu : u ∈ r₀) (hua : u ≠ a₀)
    (hub : u ≠ b₀) : u ∉ A ∪ B ∪ C ∧ ∀ s ∈ A ∪ B, ¬ G.Adj u s :=
  ⟨D.ban.2.1 u hu, fun s hs => (banister_ends D.ban D.ha₀ D.hb₀).2.2 u hu hua hub s
    (by rcases hs with hs | hs <;> simp [hs])⟩
theorem Two.final5 [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws)
    (hn3 : 3 ≤ ws.length) (hC : C = ∅) {u v : V} (hu : u ∈ r₀) (hua : u ≠ a₀) (hub : u ≠ b₀)
    (hv : v ∈ r₀) (hva : v ≠ a₀) (hvb : v ≠ b₀) (huv : G.Adj u v)
    (hQ : IsInducedPath Gᶜ (u :: (r :: ws) ++ [v])) : False := by
  have D := T.D
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwnR := T.wnRS hwn
  have hwsA := mtraj_Acomplete T.mt hwn
  have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  obtain ⟨huS, huc⟩ := D.inner hu hua hub
  obtain ⟨hvS, hvc⟩ := D.inner hv hva hvb
  have hQu : (u :: (r :: ws) ++ [v])[0]? = some u := rfl
  have hQr : (u :: (r :: ws) ++ [v])[1]? = some r := rfl
  have hQw : ∀ (j : ℕ) (w : V), ws[j]? = some w → (u :: (r :: ws) ++ [v])[j + 2]? = some w := by
    intro j w hj
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hjl]; exact hj
  have hQv : (u :: (r :: ws) ++ [v])[ws.length + 2]? = some v := by
    simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]; simp
  have hwsidx : ∀ w ∈ ws, ∃ j, j < ws.length ∧ ws[j]? = some w := fun w hw => mem_getElem? hw
  have huL : ∀ z ∈ r :: ws, u ≠ z := by
    intro z hz he; subst he
    rcases List.mem_cons.mp hz with h | h
    · exact T.rr0 (h ▸ hu)
    · exact T.wsr0 u h hu
  have hvL : ∀ z ∈ r :: ws, v ≠ z := by
    intro z hz he; subst he
    rcases List.mem_cons.mp hz with h | h
    · exact T.rr0 (h ▸ hv)
    · exact T.wsr0 v h hv
  have hur : ¬ G.Adj r u := by
    intro h
    have := (isInducedPath_adj_iff hQ hQu hQr).mpr (Or.inl rfl)
    exact (cadj.mp this).2 h.symm
  have huw : ∀ w ∈ ws, G.Adj w u := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := hwsidx w hw
    by_contra hn
    have := (isInducedPath_adj_iff hQ hQu (hQw j w hjw)).mp
      (cadj.mpr ⟨huL w (List.mem_cons_of_mem _ hw), fun h => hn h.symm⟩)
    omega
  have hvr : G.Adj r v := by
    by_contra hn
    have := (isInducedPath_adj_iff hQ hQr hQv).mp
      (cadj.mpr ⟨fun h => hvL r List.mem_cons_self h.symm, hn⟩)
    omega
  have hvw : ∀ w ∈ ws, w ≠ wn → G.Adj w v := by
    intro w hw hwn'
    obtain ⟨j, hj, hjw⟩ := hwsidx w hw
    have hjn : j ≠ ws.length - 1 := by
      intro he; subst he; exact hwn' (Option.some.inj (hjw.symm.trans hwsl))
    by_contra hn
    have := (isInducedPath_adj_iff hQ (hQw j w hjw) hQv).mp
      (cadj.mpr ⟨fun h => hvL w (List.mem_cons_of_mem _ hw) h.symm, hn⟩)
    omega
  have hwnv : ¬ G.Adj wn v := by
    intro h
    have := (isInducedPath_adj_iff hQ (hQw _ wn hwsl) hQv).mpr (Or.inl (by omega))
    exact (cadj.mp this).2 h
  have hSt := extend_compl_adj D.S.1.1 D.Ane D.Bne (fun a ha => C_empty_adj D.S hC ha)
    (fun b hb => C_empty_adj' D.S hC hb) (x := u) (y := v)
    (fun h => huS (by simp [h])) (fun h => huS (by simp [h]))
    (fun h => hvS (by simp [h])) (fun h => hvS (by simp [h])) huv huc hvc
  have hban := compl_banister (A := A) (B := B) (x := u) (y := v) T.AP
    (by
      intro z hz
      have hzS : z ∉ A ∪ B ∪ C := by
        rcases List.mem_cons.mp hz with rfl | h
        · exact T.rL.1
        · exact T.wsS z h
      exact ⟨fun h => hzS (by simp [h]), fun h => hzS (by simp [h]), fun h => huL z hz h.symm,
        fun h => hvL z hz h.symm⟩)
    rfl (last_cons hwn) T.rL.2.1 hvr (fun b hb => T.rL.2.2 b (Or.inl hb)) hur hwnR.2.1
    (huw wn (List.mem_of_getLast? hwn)) (fun a ha => hwnR.2.2 a (Or.inl ha)) hwnv
    (by
      intro z hz hzr hzn
      have hzw : z ∈ ws := by
        rcases List.mem_cons.mp hz with h | h
        · exact absurd h hzr
        · exact h
      exact ⟨hwsA z hzw hzn, T.wsB z hzw, huw z hzw, hvw z hzw hzn⟩)
  exact compl_contra D.hK hC ⟨hSt, hban, by simp; omega⟩
    (by intro z hz; rcases hz with hz | hz <;> simp [hz]) (x := u) (by simp) huS
theorem Ctx.decomp (D : Ctx G A C B r₀ a₀ b₀ xs t) : ∃ Pm, r₀ = a₀ :: Pm ++ [b₀] := by
  obtain ⟨P', hP'⟩ := List.getLast?_eq_some_iff.mp D.hb₀
  cases P' with
  | nil => have := D.len; rw [hP'] at this; simp at this
  | cons x Pm =>
    have h0 := D.ha₀
    rw [hP'] at h0; simp at h0; subst h0
    exact ⟨Pm, hP'⟩
theorem Two.leap [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws)
    (hn3 : 3 ≤ ws.length) {Pm : List V} (hr : r₀ = a₀ :: Pm ++ [b₀]) {x y : V}
    (hxX : x = r ∨ x ∈ ws) (hyX : y = r ∨ y ∈ ws) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxP : ∀ (i : ℕ) (v : V), r₀[i]? = some v → (G.Adj x v ↔ (i = 0 ∨ i = 1 ∨ i + 1 = r₀.length)))
    (hyP : ∀ (i : ℕ) (v : V), r₀[i]? = some v →
      (G.Adj y v ↔ (i = 0 ∨ i + 2 = r₀.length ∨ i + 1 = r₀.length))) : False := by
  have D := T.D
  have hlen : r₀.length = Pm.length + 2 := by rw [hr]; simp
  have hl4 := D.len
  have hPmi : ∀ (j : ℕ) (v : V), Pm[j]? = some v → r₀[j + 1]? = some v := by
    intro j v hj
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [hr]; simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hjl]; exact hj
  have hr0nd : r₀.Nodup := D.ban.1.2.1
  have hPmr : ∀ v ∈ Pm, v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
    intro v hv
    have hnd := hr0nd; rw [hr] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_append] at hnd
    refine ⟨by rw [hr]; simp [hv], fun h => hnd.1.1 (h ▸ hv), fun h => ?_⟩
    exact hnd.2.2.2 v hv b₀ (by simp) h
  have hPmp : IsInducedPath G Pm := by
    have h1 := D.ban.1; rw [hr] at h1
    have h2 := lp_drop h1 (t := 1) (by simp)
    have h3 := isInducedPath_take h2 (n := Pm.length) (by omega)
    simpa using h3
  have hXS : ∀ z, z = r ∨ z ∈ ws → z ∉ r₀ ∧ z ∉ A ∪ B ∪ C := by
    rintro z (rfl | h)
    · exact ⟨T.rr0, T.rL.1⟩
    · exact ⟨T.wsr0 z h, T.wsS z h⟩
  have hxPm : x ∉ Pm := fun h => (hXS x hxX).1 (hPmr x h).1
  have hyPm : y ∉ Pm := fun h => (hXS y hyX).1 (hPmr y h).1
  have hp1 : IsInducedPath G (x :: Pm) := by
    refine lp_cons hPmp hxPm (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
    rw [hxP (j + 1) v (hPmi j v hjv), List.head?_eq_getElem?]
    constructor
    · intro h
      have : j = 0 := by omega
      subst this; exact hjv
    · intro h
      have := nodup_idx hPmp.2.1 hjv h; omega
  have hLp : IsInducedPath G (x :: Pm ++ [y]) := by
    refine lp_snoc hp1 (fun h => ?_) (fun v hv => ?_)
    · rcases List.mem_cons.mp h with h | h
      · exact hxy h.symm
      · exact hyPm h
    · have hPl : (x :: Pm).getLast? = Pm.getLast? := by
        rw [List.getLast?_cons]
        cases h : Pm.getLast? with
        | none => simp at h; subst h; simp at hlen; omega
        | some w => rfl
      rw [hPl]
      rcases List.mem_cons.mp hv with rfl | hv
      · refine iff_of_false hnxy ?_
        intro h; exact hxPm (List.mem_of_getLast? h)
      · obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
        rw [G.adj_comm, hyP (j + 1) v (hPmi j v hjv), List.getLast?_eq_getElem?]
        constructor
        · intro h
          have : j = Pm.length - 1 := by omega
          subst this; exact hjv
        · intro h
          have := nodup_idx hPmp.2.1 hjv h; omega
  have hapex : ∀ z, z ∉ x :: Pm ++ [y] → G.Adj z x → G.Adj z y → (∀ v ∈ Pm, ¬ G.Adj z v) →
      False := by
    intro z hz hzx hzy hzP
    have := apex_odd2 (H := G) D.berge.1 hLp (by simp; omega) (u := x) (w := y) (z := z) rfl
      List.getLast?_concat hz (by
        intro v hv
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | hv | rfl
        · exact iff_of_true hzx.symm (Or.inl rfl)
        · refine iff_of_false (fun h => hzP v hv h.symm) ?_
          rintro (rfl | rfl)
          · exact hxPm hv
          · exact hyPm hv
        · exact iff_of_true hzy.symm (Or.inr rfl))
    have hev := D.r0even
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at this
    obtain ⟨k, hk⟩ := this; obtain ⟨k', hk'⟩ := hev
    omega
  have hzout : ∀ z ∈ A ∪ B ∪ C, z ∉ x :: Pm ++ [y] := by
    intro z hz h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | rfl
    · exact (hXS z hxX).2 hz
    · exact D.ban.2.1 z (hPmr z h).1 hz
    · exact (hXS z hyX).2 hz
  have hzPm : ∀ z ∈ A ∪ B ∪ C, ∀ v ∈ Pm, ¬ G.Adj z v := by
    intro z hz v hv h
    obtain ⟨hvr, hva, hvb⟩ := hPmr v hv
    exact (banister_ends D.ban D.ha₀ D.hb₀).2.2 v hvr hva hvb z hz h.symm
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwsA := mtraj_Acomplete T.mt hwn
  have hwsl : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have hw1 : ∀ w ∈ ws, ¬ G.Adj r w → ∀ a ∈ A, G.Adj w a := by
    intro w hw hn
    obtain ⟨j, hj, hjw⟩ := mem_getElem? hw
    have hidx : (r :: ws)[j + 1]? = some w := by simpa using hjw
    have := (isInducedPath_adj_iff T.AP (i := 0) rfl hidx).mp
      (cadj.mpr ⟨fun h => T.rws (h ▸ hw), hn⟩)
    have hj0 : j = 0 := by omega
    subst hj0
    have hwn' : w ≠ wn := by
      intro he; subst he; have := nodup_idx T.wsnd hjw hwsl; omega
    exact hwsA w hw hwn'
  obtain ⟨a, ha⟩ := D.Ane
  obtain ⟨b, hb⟩ := D.Bne
  have haS : a ∈ A ∪ B ∪ C := by simp [ha]
  have hbS : b ∈ A ∪ B ∪ C := by simp [hb]
  rcases hxX with rfl | hxw <;> rcases hyX with rfl | hyw
  · exact hxy rfl
  · exact hapex a (hzout a haS) (T.rL.2.1 a ha).symm
      (hw1 y hyw hnxy a ha).symm (hzPm a haS)
  · exact hapex a (hzout a haS) (hw1 x hxw (fun h => hnxy h.symm) a ha).symm
      (T.rL.2.1 a ha).symm (hzPm a haS)
  · exact hapex b (hzout b hbS) (T.wsB x hxw b hb).symm (T.wsB y hyw b hb).symm (hzPm b hbS)
theorem Two.len4 [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws)
    (hn3 : 3 ≤ ws.length) (hC : C = ∅) (h4 : r₀.length = 4) {Q : List V}
    (hQ : IsInducedPath Gᶜ Q) (hQe : Even Q.length) {v1 v2 : V} (hv1 : r₀[1]? = some v1)
    (hv2 : r₀[2]? = some v2) (hQ1 : Q.head? = some v1) (hQ2 : Q.getLast? = some v2)
    (hQi : ∀ (i : ℕ) (v : V), Q[i]? = some v → 0 < i → i + 1 < Q.length → v = r ∨ v ∈ ws) :
    False := by
  have D := T.D
  have hr0nd := D.ban.1.2.1
  have hint : ∀ (i : ℕ) (v : V), r₀[i]? = some v → 0 < i → i < 3 → v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
    intro i v hi h0 h3
    refine ⟨List.mem_of_getElem? hi, fun he => ?_, fun he => ?_⟩
    · subst he; have := nodup_idx hr0nd hi D.r00; omega
    · subst he; have := nodup_idx hr0nd hi D.r0l; omega
  obtain ⟨hv1r, hv1a, hv1b⟩ := hint 1 v1 hv1 (by omega) (by omega)
  obtain ⟨hv2r, hv2a, hv2b⟩ := hint 2 v2 hv2 (by omega) (by omega)
  have h12 : G.Adj v1 v2 := by rw [isInducedPath_adj_iff D.ban.1 hv1 hv2]; left; rfl
  obtain ⟨hv1S, hv1c⟩ := D.inner hv1r hv1a hv1b
  obtain ⟨hv2S, hv2c⟩ := D.inner hv2r hv2a hv2b
  obtain ⟨Qi, hQd⟩ : ∃ Qi, Q = v1 :: Qi ++ [v2] := by
    obtain ⟨P', hP'⟩ := List.getLast?_eq_some_iff.mp hQ2
    cases P' with
    | nil =>
      rw [hP'] at hQ1; simp at hQ1; subst hQ1; exact absurd h12 G.irrefl
    | cons x Qi =>
      rw [hP'] at hQ1; simp at hQ1; subst hQ1; exact ⟨Qi, hP'⟩
  subst hQd
  have hQlen : (v1 :: Qi ++ [v2]).length = Qi.length + 2 := by simp
  have hQip : IsInducedPath Gᶜ Qi := by
    have hne : Qi ≠ [] := by
      intro he; subst he
      have := (isInducedPath_adj_iff hQ (i := 0) (j := 1) rfl rfl).mpr (Or.inl rfl)
      exact (cadj.mp this).2 h12
    have h2 := lp_drop hQ (t := 1) (by simp)
    have h3 := isInducedPath_take h2 (n := Qi.length)
      (List.length_pos_iff.mpr hne)
    simpa using h3
  have hQiL : ∀ v ∈ Qi, v = r ∨ v ∈ ws := by
    intro v hv
    obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
    refine hQi (j + 1) v ?_ (by omega) (by rw [hQlen]; omega)
    simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hj]; exact hjv
  have hQi2 := hQ.2.1
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_append] at hQi2
  have hapex : ∀ z, z ∉ v1 :: Qi ++ [v2] → Gᶜ.Adj z v1 → Gᶜ.Adj z v2 →
      (∀ q ∈ Qi, ¬ Gᶜ.Adj z q) → False := by
    intro z hz hz1 hz2 hzq
    have hQi1 : 1 ≤ Qi.length := List.length_pos_iff.mpr hQip.1
    have := apex_odd2 (H := Gᶜ) D.berge.2 hQ (by rw [hQlen]; omega) (u := v1) (w := v2) (z := z) rfl
      List.getLast?_concat hz (by
        intro v hv
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | hv | rfl
        · exact iff_of_true hz1.symm (Or.inl rfl)
        · refine iff_of_false (fun h => hzq v hv h.symm) ?_
          rintro (rfl | rfl)
          · exact hQi2.1.1 hv
          · exact hQi2.2.2.2 v hv v (by simp) rfl
        · exact iff_of_true hz2.symm (Or.inr rfl))
    obtain ⟨k, hk⟩ := this; obtain ⟨k', hk'⟩ := hQe
    omega
  have hzout : ∀ z ∈ A ∪ B ∪ C, z ∉ v1 :: Qi ++ [v2] := by
    intro z hz h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | rfl
    · exact hv1S hz
    · rcases hQiL z h with rfl | h'
      · exact T.rL.1 hz
      · exact T.wsS z h' hz
    · exact hv2S hz
  obtain ⟨wn, hwn, -⟩ := T.wn
  have hwsA := mtraj_Acomplete T.mt hwn
  obtain ⟨a, ha⟩ := D.Ane
  obtain ⟨b, hb⟩ := D.Bne
  have haS : a ∈ A ∪ B ∪ C := by simp [ha]
  have hbS : b ∈ A ∪ B ∪ C := by simp [hb]
  have hrQ : r ∈ Qi := by
    by_contra hrQ
    refine hapex b (hzout b hbS)
      (cadj.mpr ⟨fun h => hv1S (h ▸ hbS), fun h => hv1c b (Or.inr hb) h.symm⟩)
      (cadj.mpr ⟨fun h => hv2S (h ▸ hbS), fun h => hv2c b (Or.inr hb) h.symm⟩) ?_
    intro q hq h
    rcases hQiL q hq with rfl | hqw
    · exact hrQ hq
    · exact (cadj.mp h).2 (T.wsB q hqw b hb).symm
  have hwnQ : wn ∈ Qi := by
    by_contra hwQ
    refine hapex a (hzout a haS)
      (cadj.mpr ⟨fun h => hv1S (h ▸ haS), fun h => hv1c a (Or.inl ha) h.symm⟩)
      (cadj.mpr ⟨fun h => hv2S (h ▸ haS), fun h => hv2c a (Or.inl ha) h.symm⟩) ?_
    intro q hq h
    rcases hQiL q hq with rfl | hqw
    · exact (cadj.mp h).2 (T.rL.2.1 a ha).symm
    · have hqn : q ≠ wn := fun he => hwQ (he ▸ hq)
      exact (cadj.mp h).2 (hwsA q hqw hqn a ha).symm
  rcases subpath_ends T.AP hQip (fun v hv => by
      rcases hQiL v hv with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h) (by simp; omega) rfl (last_cons hwn) hrQ hwnQ with
    he | he
  · subst he
    exact T.final5 hn3 hC hv1r hv1a hv1b hv2r hv2a hv2b h12 hQ
  · have hQr := lp_reverse hQ
    rw [he] at hQr
    have e : (v1 :: (r :: ws).reverse ++ [v2]).reverse = v2 :: (r :: ws) ++ [v1] := by simp
    rw [e] at hQr
    exact T.final5 hn3 hC hv2r hv2a hv2b hv1r hv1a hv1b h12.symm hQr
theorem Two.c5 [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) :
    ws.length = 1 := by
  classical
  by_contra hn1
  have D := T.D
  have hn3 : 3 ≤ ws.length := by
    obtain ⟨k, hk⟩ := T.nodd
    have : ws.length ≠ 0 := fun h => T.mt.1 (List.length_eq_zero_iff.mp h)
    omega
  have hC := T.Cempty hn3
  set X : Finset V := (r :: ws).toFinset with hX
  have hXm : ∀ x, x ∈ X ↔ x = r ∨ x ∈ ws := by
    intro x; rw [hX, List.mem_toFinset, List.mem_cons]
  have hXc : (Gᶜ.induce (X : Set V)).Connected := lp_finset_connected T.AP
  have hr0nd := D.ban.1.2.1
  have hl4 := D.len
  have hW := SPGT.RR.wonderful_lists D.berge hXc D.ban.1 D.r0even
    (by
      intro v hv hvX
      rcases (hXm v).mp hvX with rfl | h
      · exact T.rr0 hv
      · exact T.wsr0 v h hv)
    D.ha₀ D.hb₀
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | h
      · exact T.a0r
      · exact (T.wsa0 x h).symm)
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | h
      · exact T.rb.symm
      · exact T.bW x h)
  have hc4 : ∀ (i : ℕ) (u : V), r₀[i]? = some u → 0 < i → i + 1 < r₀.length →
      (∀ x ∈ X, G.Adj u x) → False := by
    intro i u hu hi0 hil hux
    have hur := List.mem_of_getElem? hu
    have hua : u ≠ a₀ := by
      intro he; subst he; have := nodup_idx hr0nd hu D.r00; omega
    have hub : u ≠ b₀ := by
      intro he; subst he; have := nodup_idx hr0nd hu D.r0l; omega
    exact T.c4 u hur hua hub ⟨hux r ((hXm r).mpr (Or.inl rfl)),
      fun w hw => hux w ((hXm w).mpr (Or.inr hw))⟩
  rcases hW with ⟨i, u, w, hu, hw, hux, hwx⟩ | ⟨-, x, hxX, y, hyX, hxy, hnxy, hxP, hyP⟩ |
      ⟨h4, Q, hQ, hQe, ⟨v1, v2, hv1, hv2, hQ1, hQ2⟩, hQi⟩
  · have hil := (List.getElem?_eq_some_iff.mp hw).1
    by_cases hi0 : i = 0
    · subst hi0; exact hc4 1 w hw (by omega) (by omega) hwx
    · exact hc4 i u hu (by omega) (by omega) hux
  · obtain ⟨Pm, hPm⟩ := D.decomp
    exact T.leap hn3 hPm ((hXm x).mp hxX) ((hXm y).mp hyX) hxy hnxy hxP hyP
  · exact T.len4 hn3 hC h4 hQ hQe hv1 hv2 hQ1 hQ2
      (fun i v hv hi0 hil => (hXm v).mp (hQi i v hv hi0 hil))
theorem path4 {H : SimpleGraph V} {p q u w : V} (hpq : H.Adj p q) (hqu : H.Adj q u)
    (huw : H.Adj u w) (hpu : ¬ H.Adj p u) (hpw : ¬ H.Adj p w) (hqw : ¬ H.Adj q w) (hpw' : p ≠ w)
    (hpu' : p ≠ u) (hqw' : q ≠ w) :
    IsInducedPath H [p, q, u, w] := by
  have h1 : IsInducedPath H [q, u, w] := by
    refine lp_cons (ip2 huw) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨H.ne_of_adj hqu, hqw'⟩) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact iff_of_true hqu rfl
    · refine iff_of_false hqw ?_
      intro h; exact H.ne_of_adj huw (Option.some.inj h)
  refine lp_cons h1 ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨H.ne_of_adj hpq, hpu', hpw'⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact iff_of_true hpq rfl
    · refine iff_of_false hpu ?_
      intro h; exact H.ne_of_adj hqu (Option.some.inj h)
    · refine iff_of_false hpw ?_
      intro h; exact hqw' (Option.some.inj h)
theorem Ctx.leapPath (D : Ctx G A C B r₀ a₀ b₀ xs t) {Pm : List V}
    (hr : r₀ = a₀ :: Pm ++ [b₀]) {x y : V} (hxr : x ∉ r₀) (hyr : y ∉ r₀) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y)
    (hxP : ∀ (i : ℕ) (v : V), r₀[i]? = some v → (G.Adj x v ↔ (i = 0 ∨ i = 1 ∨ i + 1 = r₀.length)))
    (hyP : ∀ (i : ℕ) (v : V), r₀[i]? = some v →
      (G.Adj y v ↔ (i = 0 ∨ i + 2 = r₀.length ∨ i + 1 = r₀.length))) :
    IsInducedPath G (x :: Pm ++ [y]) ∧ (∀ v ∈ Pm, v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀) ∧
      r₀.length = Pm.length + 2 := by
  have hlen : r₀.length = Pm.length + 2 := by rw [hr]; simp
  have hl4 := D.len
  have hPmi : ∀ (j : ℕ) (v : V), Pm[j]? = some v → r₀[j + 1]? = some v := by
    intro j v hj
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [hr]; simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hjl]; exact hj
  have hr0nd : r₀.Nodup := D.ban.1.2.1
  have hPmr : ∀ v ∈ Pm, v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
    intro v hv
    have hnd := hr0nd; rw [hr] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_append] at hnd
    refine ⟨by rw [hr]; simp [hv], fun h => hnd.1.1 (h ▸ hv), fun h => ?_⟩
    exact hnd.2.2.2 v hv b₀ (by simp) h
  have hPmp : IsInducedPath G Pm := by
    have h1 := D.ban.1; rw [hr] at h1
    have h2 := lp_drop h1 (t := 1) (by simp)
    have h3 := isInducedPath_take h2 (n := Pm.length) (by omega)
    simpa using h3
  have hxPm : x ∉ Pm := fun h => hxr (hPmr x h).1
  have hyPm : y ∉ Pm := fun h => hyr (hPmr y h).1
  have hp1 : IsInducedPath G (x :: Pm) := by
    refine lp_cons hPmp hxPm (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
    rw [hxP (j + 1) v (hPmi j v hjv), List.head?_eq_getElem?]
    constructor
    · intro h
      have : j = 0 := by omega
      subst this; exact hjv
    · intro h
      have := nodup_idx hPmp.2.1 hjv h; omega
  refine ⟨?_, hPmr, hlen⟩
  refine lp_snoc hp1 (fun h => ?_) (fun v hv => ?_)
  · rcases List.mem_cons.mp h with h | h
    · exact hxy h.symm
    · exact hyPm h
  · have hPl : (x :: Pm).getLast? = Pm.getLast? := by
      rw [List.getLast?_cons]
      cases h : Pm.getLast? with
      | none => simp at h; subst h; simp at hlen; omega
      | some w => rfl
    rw [hPl]
    rcases List.mem_cons.mp hv with rfl | hv
    · refine iff_of_false hnxy ?_
      intro h; exact hxPm (List.mem_of_getLast? h)
    · obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
      rw [G.adj_comm, hyP (j + 1) v (hPmi j v hjv), List.getLast?_eq_getElem?]
      constructor
      · intro h
        have : j = Pm.length - 1 := by omega
        subst this; exact hjv
      · intro h
        have := nodup_idx hPmp.2.1 hjv h; omega
theorem Two.pathP [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) {w1 : V}
    (hw1 : ws = [w1]) :
    ∃ Pp, IsInducedPath G Pp ∧ Pp.head? = some r ∧ Pp.getLast? = some w1 ∧ Even Pp.length ∧
      4 ≤ Pp.length ∧ ∀ v ∈ Pp, v ≠ r → v ≠ w1 → v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
  classical
  have D := T.D
  set X : Finset V := (r :: ws).toFinset with hX
  have hXm : ∀ x, x ∈ X ↔ x = r ∨ x = w1 := by
    intro x; rw [hX, List.mem_toFinset, hw1]; simp
  have hXc : (Gᶜ.induce (X : Set V)).Connected := lp_finset_connected T.AP
  have hw1ws : w1 ∈ ws := by rw [hw1]; simp
  have hr0nd := D.ban.1.2.1
  have hl4 := D.len
  have hrw : r ≠ w1 := fun h => T.rws (h ▸ hw1ws)
  have hnrw : ¬ G.Adj r w1 := by
    have := (isInducedPath_adj_iff T.AP (i := 0) (j := 1) rfl (by rw [hw1]; rfl)).mpr
      (Or.inl rfl)
    exact (cadj.mp this).2
  have hXr0 : ∀ x, x = r ∨ x = w1 → x ∉ r₀ := by
    rintro x (rfl | rfl)
    · exact T.rr0
    · exact T.wsr0 x hw1ws
  have hW := SPGT.RR.wonderful_lists D.berge hXc D.ban.1 D.r0even
    (fun v hv hvX => hXr0 v ((hXm v).mp hvX) hv) D.ha₀ D.hb₀
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | rfl
      · exact T.a0r
      · exact (T.wsa0 x hw1ws).symm)
    (by
      intro x hx
      rcases (hXm x).mp hx with rfl | rfl
      · exact T.rb.symm
      · exact T.bW x hw1ws)
  have hc4 : ∀ (i : ℕ) (u : V), r₀[i]? = some u → 0 < i → i + 1 < r₀.length →
      (∀ x ∈ X, G.Adj u x) → False := by
    intro i u hu hi0 hil hux
    have hur := List.mem_of_getElem? hu
    have hua : u ≠ a₀ := by
      intro he; subst he; have := nodup_idx hr0nd hu D.r00; omega
    have hub : u ≠ b₀ := by
      intro he; subst he; have := nodup_idx hr0nd hu D.r0l; omega
    refine T.c4 u hur hua hub ⟨hux r ((hXm r).mpr (Or.inl rfl)), fun w hw => ?_⟩
    rw [hw1] at hw; simp at hw; subst hw
    exact hux w ((hXm w).mpr (Or.inr rfl))
  rcases hW with ⟨i, u, w, hu, hw, hux, hwx⟩ | ⟨-, x, hxX, y, hyX, hxy, hnxy, hxP, hyP⟩ |
      ⟨h4, Q, hQ, hQe, ⟨v1, v2, hv1, hv2, hQ1, hQ2⟩, hQi⟩
  · exfalso
    have hil := (List.getElem?_eq_some_iff.mp hw).1
    by_cases hi0 : i = 0
    · subst hi0; exact hc4 1 w hw (by omega) (by omega) hwx
    · exact hc4 i u hu (by omega) (by omega) hux
  · obtain ⟨Pm, hPm⟩ := D.decomp
    have hxX' := (hXm x).mp hxX
    have hyX' := (hXm y).mp hyX
    obtain ⟨hL, hPmr, hlen⟩ := D.leapPath hPm (hXr0 x hxX') (hXr0 y hyX') hxy hnxy hxP hyP
    have hev : Even (x :: Pm ++ [y]).length := by
      have := D.r0even; rw [hlen] at this; simpa using this
    have hint : ∀ v ∈ x :: Pm ++ [y], v ≠ r → v ≠ w1 → v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
      intro v hv hvr hvw
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | hv | rfl
      · rcases hxX' with h | h
        · exact absurd h hvr
        · exact absurd h hvw
      · exact hPmr v hv
      · rcases hyX' with h | h
        · exact absurd h hvr
        · exact absurd h hvw
    have h4' : 4 ≤ (x :: Pm ++ [y]).length := by simp; omega
    rcases hxX' with rfl | rfl <;> rcases hyX' with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨_, hL, rfl, List.getLast?_concat, hev, h4', hint⟩
    · refine ⟨_, lp_reverse hL, ?_, ?_, by simpa using hev, by simpa using h4', fun v hv =>
        hint v (List.mem_reverse.mp hv)⟩
      · rw [List.head?_reverse]; exact List.getLast?_concat
      · rw [List.getLast?_reverse]; rfl
    · exact absurd rfl hxy
  · 
    have hint : ∀ (i : ℕ) (v : V), r₀[i]? = some v → 0 < i → i < 3 →
        v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
      intro i v hi h0 h3
      refine ⟨List.mem_of_getElem? hi, fun he => ?_, fun he => ?_⟩
      · subst he; have := nodup_idx hr0nd hi D.r00; omega
      · subst he; have := nodup_idx hr0nd hi D.r0l; omega
    obtain ⟨hv1r, hv1a, hv1b⟩ := hint 1 v1 hv1 (by omega) (by omega)
    obtain ⟨hv2r, hv2a, hv2b⟩ := hint 2 v2 hv2 (by omega) (by omega)
    have h12 : G.Adj v1 v2 := by rw [isInducedPath_adj_iff D.ban.1 hv1 hv2]; left; rfl
    obtain ⟨Qi, hQd⟩ : ∃ Qi, Q = v1 :: Qi ++ [v2] := by
      obtain ⟨P', hP'⟩ := List.getLast?_eq_some_iff.mp hQ2
      cases P' with
      | nil =>
        rw [hP'] at hQ1; simp at hQ1; subst hQ1; exact absurd h12 G.irrefl
      | cons x Qi =>
        rw [hP'] at hQ1; simp at hQ1; subst hQ1; exact ⟨Qi, hP'⟩
    subst hQd
    have hQiX : ∀ v ∈ Qi, v = r ∨ v = w1 := by
      intro v hv
      obtain ⟨j, hj, hjv⟩ := mem_getElem? hv
      refine (hXm v).mp (hQi (j + 1) v ?_ (by omega) (by simp; omega))
      simp only [List.cons_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left hj]; exact hjv
    have hQind : Qi.Nodup :=
      List.Nodup.sublist ((List.sublist_append_left Qi [v2]).trans (List.sublist_cons_self v1 _))
        hQ.2.1
    have hQi2 : Qi.length = 2 := by
      have hle : Qi.length ≤ 2 := by
        have : Qi.toFinset ⊆ {r, w1} := by
          intro v hv
          rcases hQiX v (List.mem_toFinset.mp hv) with rfl | rfl <;> simp
        have h1 := Finset.card_le_card this
        rw [List.toFinset_card_of_nodup hQind] at h1
        exact h1.trans (Finset.card_le_two)
      have hne : Qi ≠ [] := by
        intro he; subst he
        have := (isInducedPath_adj_iff hQ (i := 0) (j := 1) rfl rfl).mpr (Or.inl rfl)
        exact (cadj.mp this).2 h12
      have := List.length_pos_iff.mpr hne
      obtain ⟨k, hk⟩ := hQe
      simp at hk
      omega
    obtain ⟨p, q, rfl⟩ : ∃ p q, Qi = [p, q] := by
      match Qi, hQi2 with
      | [p, q], _ => exact ⟨p, q, rfl⟩
    have hQ' : IsInducedPath Gᶜ [v1, p, q, v2] := hQ
    have hQnd : [v1, p, q, v2].Nodup := hQ'.2.1
    have adjQ : ∀ (i j : ℕ) (a b : V), [v1, p, q, v2][i]? = some a →
        [v1, p, q, v2][j]? = some b → (Gᶜ.Adj a b ↔ (i + 1 = j ∨ j + 1 = i)) :=
      fun i j a b ha hb => isInducedPath_adj_iff hQ' ha hb
    have hpX := hQiX p (by simp)
    have hqX := hQiX q (by simp)
    have hv1p : ¬ G.Adj v1 p := fun h => (cadj.mp ((adjQ 0 1 v1 p rfl rfl).mpr (Or.inl rfl))).2 h
    have hqv2 : ¬ G.Adj q v2 := fun h => (cadj.mp ((adjQ 2 3 q v2 rfl rfl).mpr (Or.inl rfl))).2 h
    have hpq : ¬ G.Adj p q := fun h => (cadj.mp ((adjQ 1 2 p q rfl rfl).mpr (Or.inl rfl))).2 h
    have hne1 : v1 ≠ q := by intro h; subst h; simp at hQnd
    have hne2 : p ≠ v2 := by intro h; subst h; simp at hQnd
    have hv1q : G.Adj v1 q := by
      by_contra hn
      have := (adjQ 0 2 v1 q rfl rfl).mp (cadj.mpr ⟨hne1, hn⟩); omega
    have hpv2 : G.Adj p v2 := by
      by_contra hn
      have := (adjQ 1 3 p v2 rfl rfl).mp (cadj.mpr ⟨hne2, hn⟩); omega
    have hv12 : v1 ≠ v2 := G.ne_of_adj h12
    have hpqne : p ≠ q := by
      intro h; subst h; simp at hQnd
    have hv1r0 : ∀ z, z = r ∨ z = w1 → z ≠ v1 ∧ z ≠ v2 := fun z hz =>
      ⟨fun h => hXr0 z hz (h ▸ hv1r), fun h => hXr0 z hz (h ▸ hv2r)⟩
    have hint2 : ∀ v ∈ [r, v2, v1, w1] ++ [r, v1, v2, w1], v ≠ r → v ≠ w1 →
        v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀ := by
      intro v hv hvr hvw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (h | h | h | h) | (h | h | h | h) <;> subst h <;>
        first | exact absurd rfl hvr | exact absurd rfl hvw | exact ⟨hv1r, hv1a, hv1b⟩ |
          exact ⟨hv2r, hv2a, hv2b⟩
    rcases hpX with rfl | rfl <;> rcases hqX with rfl | rfl
    · exact absurd rfl hpqne
    · 
      refine ⟨[p, v2, v1, q], path4 hpv2 h12.symm hv1q (fun h => hv1p h.symm) hpq
        (fun h => hqv2 h.symm) hpqne
        (hv1r0 p (Or.inl rfl)).1 (hv1r0 q (Or.inr rfl)).2.symm, rfl, rfl,
        ⟨2, rfl⟩, by simp, fun v hv hvr hvw => hint2 v (by simp at hv ⊢; tauto) hvr hvw⟩
    · 
      refine ⟨[q, v1, v2, p], path4 hv1q.symm h12 hpv2.symm (fun h => hqv2 h) (fun h => hpq h.symm)
        (fun h => hv1p h) (Ne.symm hpqne) (hv1r0 q (Or.inl rfl)).2 (hv1r0 p (Or.inr rfl)).1.symm,
        rfl, rfl, ⟨2, rfl⟩, by simp, fun v hv hvr hvw => hint2 v (by simp at hv ⊢; tauto) hvr hvw⟩
    · exact absurd rfl hpqne
theorem Two.Rp [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) {w1 : V}
    (hw1 : ws = [w1]) :
    ∃ R' r' h4, SPGT.IsOptimalBanister G A C B xs w1 R' ∧ R'.head? = some r' ∧
      SPGT.IsEarliestNonnbr G xs xs.length r' h4 ∧ h4 < h' ∧
      (∀ x ∈ r₀, x ≠ a₀ → ∀ y ∈ R', y ≠ w1 → x ≠ y ∧ ¬ G.Adj x y) ∧ r ∉ R' := by
  have D := T.D
  obtain ⟨⟨w1, hw1h, hw1x, hnw1⟩, -, -, -⟩ := T.tf
  rw [hw1] at hw1h; simp at hw1h; subst hw1h
  have hRS : IsRightStar G A C B w1 := T.wnRS (by rw [hw1]; rfl)
  obtain ⟨R, r'', hR, hr'', hl, h0, y, h0lt, hy, hny⟩ :=
    D.hxs.2.2.2 h' w1 hw1x (fun a ha => hRS.2.2 a (Or.inl ha))
  obtain ⟨R', r', h4, hopt', hr', he4, hle⟩ := exists_optimal hR hr'' hl hy hny
  have h4lt : h4 < h' := by omega
  have hno : ¬ ∃ (R' : List V) (a' : V) (h'' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
      R'.getLast? = some b₀ ∧ SPGT.IsEarliestNonnbr G xs xs.length a' h'' ∧ h'' < h' := by
    obtain ⟨-, -, a, h5, ha, he5, hn5⟩ := T.hopt
    simp at ha; subst ha
    have := earliest_unique he5 T.he; subst this
    exact hn5
  obtain ⟨y4, hy4, hny4⟩ := he4.2.1
  have hsep := banister_sep D.Ane hno D.ban D.ha₀ D.hb₀ hopt'.1 hr' hopt'.2.1 h4lt hy4 hny4
  refine ⟨R', r', h4, hopt', hr', he4, h4lt, hsep, fun hrR => ?_⟩
  have := banister_mem_Acomplete hopt'.1 hr' D.Ane hrR T.rL.2.1
  subst this
  have := earliest_unique he4 T.he; omega
theorem Two.noNbr [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) {w1 : V}
    (hw1 : ws = [w1]) {Pp : List V} (hPp : IsInducedPath G Pp) (hPr : Pp.head? = some r)
    (hPw : Pp.getLast? = some w1) (hPe : Even Pp.length) (hP4 : 4 ≤ Pp.length)
    (hPi : ∀ v ∈ Pp, v ≠ r → v ≠ w1 → v ∈ r₀ ∧ v ≠ a₀ ∧ v ≠ b₀)
    {R' : List V} (hR'p : IsInducedPath G R') (hR'w : R'.getLast? = some w1)
    (hsep : ∀ x ∈ r₀, x ≠ a₀ → ∀ y ∈ R', y ≠ w1 → x ≠ y ∧ ¬ G.Adj x y) (hrR : r ∉ R') :
    ∀ y ∈ R', ¬ G.Adj r y := by
  classical
  have D := T.D
  have hw1ws : w1 ∈ ws := by rw [hw1]; simp
  have hnrw : ¬ G.Adj r w1 := by
    have := (isInducedPath_adj_iff T.AP (i := 0) (j := 1) rfl (by rw [hw1]; rfl)).mpr
      (Or.inl rfl)
    exact (cadj.mp this).2
  have hw1r0 : w1 ∉ r₀ := T.wsr0 w1 hw1ws
  have hb0w : G.Adj w1 b₀ := (T.bW w1 hw1ws).symm
  have hbr0 : b₀ ∈ r₀ := List.mem_of_getLast? D.hb₀
  have hb0a : b₀ ≠ a₀ := D.ab.symm
  intro y0 hy0 hry0
  obtain ⟨iu, u, hiu, hru, hlast⟩ := exists_last (fun v => G.Adj r v) ⟨y0, hy0, hry0⟩
  have hR'nd := hR'p.2.1
  have hR'len : R'.length - 1 < R'.length := by
    have := List.length_pos_iff.mpr hR'p.1; omega
  have hR'l : R'[R'.length - 1]? = some w1 := by rw [← List.getLast?_eq_getElem?]; exact hR'w
  have hiul : iu < R'.length := (List.getElem?_eq_some_iff.mp hiu).1
  have huw : u ≠ w1 := fun h => hnrw (h ▸ hru)
  have hiul' : iu + 1 < R'.length := by
    by_contra hc
    have : iu = R'.length - 1 := by omega
    rw [this, hR'l] at hiu; cases hiu; exact huw rfl
  set T' := R'.drop iu with hT'
  have hT'p : IsInducedPath G T' := lp_drop hR'p hiul
  have hT'0 : T'.head? = some u := drop_head hiu
  have hT'k : T'.getLast? = some w1 := drop_last hiul hR'w
  have hT'len : T'.length = R'.length - iu := by simp [hT']
  have hT'R : ∀ x ∈ T', x ∈ R' := fun x hx => List.mem_of_mem_drop hx
  have hT'r : ∀ x ∈ T', G.Adj x r ↔ x = u := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := mem_drop_idx hx
    constructor
    · intro hxr
      rcases Nat.lt_or_eq_of_le hj with hj | hj
      · exact absurd hxr.symm (hlast j hj x hjx)
      · subst hj; rw [hiu] at hjx; cases hjx; rfl
    · rintro rfl; exact hru.symm
  have hsepR : ∀ x ∈ T', x ≠ w1 → ∀ v ∈ r₀, v ≠ a₀ → v ≠ x ∧ ¬ G.Adj x v := by
    intro x hx hxw v hv hva
    obtain ⟨h1, h2⟩ := hsep v hv hva x (hT'R x hx) hxw
    exact ⟨h1, fun h => h2 h.symm⟩
  have hrb : r ≠ b₀ := fun h => T.rr0 (h ▸ hbr0)
  have hE1 := hole_even3 D.berge.1 (p := T') (q := [b₀, r]) hT'p (ip2 T.rb.symm) hT'0 hT'k rfl rfl
    (by
      intro x hx hxq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
      rcases hxq with rfl | rfl
      · by_cases hxw : x = w1
        · subst hxw; exact hw1r0 hbr0
        · exact (hsepR x hx hxw x hbr0 hb0a).1 rfl
      · exact hrR (hT'R x hx))
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · by_cases hxw : x = w1
        · subst hxw; simp [hb0w]
        · refine iff_of_false (hsepR x hx hxw y hbr0 hb0a).2 ?_
          rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · exact hxw h1
          · exact hrb h2.symm
      · rw [hT'r x hx]
        constructor
        · intro h; exact Or.inr ⟨h, rfl⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h hrb
          · exact h)
    (by simp; omega)
  set Pq := Pp.take (Pp.length - 1) with hPq
  have hPnd := hPp.2.1
  have hPl : Pp[Pp.length - 1]? = some w1 := by rw [← List.getLast?_eq_getElem?]; exact hPw
  have hP0 : Pp[0]? = some r := by rw [← List.head?_eq_getElem?]; exact hPr
  have hPqp : IsInducedPath G Pq := isInducedPath_take hPp (by omega)
  have hPqlen : Pq.length = Pp.length - 1 := by simp [hPq]
  obtain ⟨z, hz⟩ : ∃ z, Pp[Pp.length - 2]? = some z :=
    ⟨Pp[Pp.length - 2], List.getElem?_eq_getElem (by omega)⟩
  have hPq0 : Pq.head? = some r := by rw [hPq, List.head?_take]; simp [hPr]; omega
  have hPqk : Pq.getLast? = some z := by
    rw [List.getLast?_eq_getElem?, hPqlen, hPq, List.getElem?_take]
    rw [if_pos (by omega), show Pp.length - 1 - 1 = Pp.length - 2 by omega]; exact hz
  have hPqm : ∀ y ∈ Pq, ∃ j, j < Pp.length - 1 ∧ Pp[j]? = some y := fun y hy => mem_take_idx hy
  have hPqw : ∀ y ∈ Pq, y ≠ w1 := by
    intro y hy he; subst he
    obtain ⟨j, hj, hjy⟩ := hPqm y hy
    have := nodup_idx hPnd hjy hPl; omega
  have hPqi : ∀ y ∈ Pq, y ≠ r → y ∈ r₀ ∧ y ≠ a₀ :=
    fun y hy hyr => let h := hPi y (List.mem_of_mem_take hy) hyr (hPqw y hy); ⟨h.1, h.2.1⟩
  have hzr : z ≠ r := by
    intro he; subst he; have := nodup_idx hPnd hz hP0; omega
  have hE2 := hole_even3 D.berge.1 (p := T') (q := Pq.reverse) hT'p (lp_reverse hPqp) hT'0 hT'k
    (by rw [List.head?_reverse]; exact hPqk) (by rw [List.getLast?_reverse]; exact hPq0)
    (by
      intro x hx hxq
      have hxq' := List.mem_reverse.mp hxq
      by_cases hxr : x = r
      · exact hrR (hxr ▸ hT'R x hx)
      · obtain ⟨h1, h2⟩ := hPqi x hxq' hxr
        by_cases hxw : x = w1
        · exact hPqw x hxq' hxw
        · exact (hsepR x hx hxw x h1 h2).1 rfl)
    (by
      intro x hx y hy
      have hy' := List.mem_reverse.mp hy
      by_cases hyr : y = r
      · subst hyr
        rw [hT'r x hx]
        constructor
        · intro h; exact Or.inr ⟨h, rfl⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h.symm hzr
          · exact h
      · obtain ⟨hyr0, hya⟩ := hPqi y hy' hyr
        by_cases hxw : x = w1
        · subst hxw
          obtain ⟨j, hj, hjy⟩ := hPqm y hy'
          rw [G.adj_comm, isInducedPath_adj_iff hPp hjy hPl]
          constructor
          · intro h
            have : j = Pp.length - 2 := by omega
            subst this; rw [hz] at hjy; cases hjy; exact Or.inl ⟨rfl, rfl⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · subst h; have := nodup_idx hPnd hjy hz; omega
            · exact absurd h huw.symm
        · refine iff_of_false (hsepR x hx hxw y hyr0 hya).2 ?_
          rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · exact hxw h1
          · exact hyr h2)
    (by simp; omega)
  obtain ⟨k1, hk1⟩ := hE1
  obtain ⟨k2, hk2⟩ := hE2
  obtain ⟨k3, hk3⟩ := hPe
  simp at hk1 hk2
  omega
theorem Two.final [Fintype V] [DecidableEq V] (T : Two G A C B r₀ a₀ b₀ xs t r h' ws) : False := by
  classical
  have D := T.D
  obtain ⟨w1, hw1⟩ : ∃ w1, ws = [w1] := by
    have := T.c5
    match ws, this with
    | [w], _ => exact ⟨w, rfl⟩
  have hw1ws : w1 ∈ ws := by rw [hw1]; simp
  have hnrw : ¬ G.Adj r w1 := by
    have := (isInducedPath_adj_iff T.AP (i := 0) (j := 1) rfl (by rw [hw1]; rfl)).mpr
      (Or.inl rfl)
    exact (cadj.mp this).2
  have hRS : IsRightStar G A C B w1 := T.wnRS (by rw [hw1]; rfl)
  obtain ⟨Pp, hPp, hPr, hPw, hPe, hP4, hPi⟩ := T.pathP hw1
  obtain ⟨R', r', h4, hopt', hr', he4, h4lt, hsep, hrR⟩ := T.Rp hw1
  have hR' := hopt'.1
  have hR'w := hopt'.2.1
  have hno := T.noNbr hw1 hPp hPr hPw hPe hP4 hPi hR'.1 hR'w hsep hrR
  obtain ⟨hr'L, -, hR'int⟩ := banister_ends hR' hr' hR'w
  have hrxs : r ∉ xs := T.hws.1
  have hr'xs : r' ∉ xs := by
    intro h
    obtain ⟨b, hb⟩ := D.Bne
    exact hr'L.2.2 b (Or.inl hb) (D.xsB r' h b hb)
  obtain ⟨y4, hy4, hny4⟩ := he4.2.1
  obtain ⟨vs, hvs⟩ := traj_exists D.hxs hr'xs hr'L.2.1 ⟨y4, List.mem_of_getElem? hy4, hny4⟩
  obtain ⟨-, hvsidx, hvsm, -⟩ := traj_facts D.hxs hvs he4
  have hvsx : ∀ v ∈ vs, v ∈ xs := hvsm.2.1
  have hrvs : ∀ v ∈ vs, G.Adj r v := by
    intro v hv
    obtain ⟨s, hs, hsv⟩ := hvsidx v hv
    exact T.he.2.2 s (by omega) v hsv
  have hr'R : r' ∈ R' := List.mem_of_mem_head? hr'
  have hrr' : ¬ G.Adj r r' := hno r' hr'R
  obtain ⟨-, hb | ⟨hR2, m, hm, hm1, hmn, hQ⟩⟩ :=
    SPGT.S13.lemma_13_1 G D.berge D.hK4 D.prism D.one D.two A C B r₀ D.hK xs D.hxs w1 hRS R'
      hopt' r' hr' vs hvs
  · 
    obtain ⟨vm, hvm, a1, ha1A, hvma1⟩ : ∃ vm, vs.getLast? = some vm ∧ ∃ a ∈ A, ¬ G.Adj vm a := by
      cases h : vs.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hvsm.1
      | some v => exact ⟨v, rfl, hvsm.2.2.1 v h⟩
    have ha1S : a1 ∈ A ∪ B ∪ C := by simp [ha1A]
    have ha1R' : a1 ∉ R' := fun h => hR'.2.1 a1 h ha1S
    have hR'0 : R'[0]? = some r' := by rw [← List.head?_eq_getElem?]; exact hr'
    have hP1 : IsInducedPath G (a1 :: R') := by
      refine lp_cons hR'.1 ha1R' (fun v hv => ?_)
      rw [hr']
      constructor
      · intro h
        by_contra hne
        have hne' : v ≠ r' := fun h' => hne (by rw [h'])
        by_cases hvw : v = w1
        · subst hvw; exact hRS.2.2 a1 (Or.inl ha1A) h.symm
        · exact hR'int v hv hne' hvw a1 ha1S h.symm
      · intro h; simp at h; subst h; exact (hr'L.2.1 a1 ha1A).symm
    have hrL := T.rL
    have hra1 : r ≠ a1 := fun h => hrL.1 (h ▸ ha1S)
    have hP : IsInducedPath G (r :: a1 :: R') := by
      refine lp_cons hP1 (by
        simp only [List.mem_cons, not_or]; exact ⟨hra1, hrR⟩) (fun v hv => ?_)
      simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact iff_of_true (hrL.2.1 _ ha1A) rfl
      · exact iff_of_false (hno v hv) (fun h => ha1R' (h ▸ hv))
    have hPlen : Even (r :: a1 :: R').length := by
      obtain ⟨k, hk⟩ := D.baneven hR'; exact ⟨k + 1, by simp; omega⟩
    have hw1V : ∀ x ∈ vs.toFinset, G.Adj w1 x := by
      intro x hx
      exact ((hb w1 (List.mem_of_getLast? hR'w)).mpr rfl) x (List.mem_toFinset.mp hx)
    have hmemP : ∀ v ∈ r :: a1 :: R', v = r ∨ v = a1 ∨ v ∈ R' := by
      intro v hv; simp only [List.mem_cons] at hv; tauto
    have hVc : ∀ u ∈ r :: a1 :: R', (∀ x ∈ vs.toFinset, G.Adj u x) → u = r ∨ u = w1 := by
      intro u hu hc
      rcases hmemP u hu with rfl | rfl | hu
      · exact Or.inl rfl
      · exact absurd (hc vm (List.mem_toFinset.mpr (List.mem_of_getLast? hvm)))
          (fun h' => hvma1 h'.symm)
      · exact Or.inr ((hb u hu).mp (fun w hw => hc w (List.mem_toFinset.mpr hw)))
    have hvsAP : IsInducedPath Gᶜ vs := by
      have h1 := lp_drop (traj_facts D.hxs hvs he4).2.2.2 (t := 1) (by simp; exact List.length_pos_iff.mpr hvsm.1)
      simpa using h1
    have hvsX := lp_finset_connected hvsAP
    obtain ⟨b1, hb1B, hab1⟩ := exists_nonnbr_B D.S ha1S
    have hb1S : b1 ∈ A ∪ B ∪ C := by simp [hb1B]
    have hPnd := hP.2.1
    have hPl : (r :: a1 :: R')[(r :: a1 :: R').length - 1]? = some w1 := by
      rw [← List.getLast?_eq_getElem?]; exact last_cons (last_cons hR'w)
    obtain ⟨i, u, hi0, hil, hiu, hadj⟩ := cor21_lists D.berge hvsX hP hPlen
      (by
        intro v hv hvX
        have hvX' := List.mem_toFinset.mp hvX
        rcases hmemP v hv with rfl | rfl | hv
        · exact hrxs (hvsx _ hvX')
        · exact D.xsS _ (hvsx _ hvX') ha1S
        · exact hR'.2.1 v hv (by
            by_contra hvS
            have hvw : v = w1 := by
              by_contra hvw
              obtain ⟨b', hb'⟩ := D.Bne
              have hB := D.xsB v (hvsx v hvX') b' hb'
              by_cases hvr : v = r'
              · subst hvr; exact hr'L.2.2 b' (Or.inl hb') hB
              · exact hR'int v hv hvr hvw b' (by simp [hb']) hB
            subst hvw
            exact G.irrefl (hw1V v hvX)))
      rfl (last_cons (last_cons hR'w))
      (fun x hx => hrvs x (List.mem_toFinset.mp hx)) hw1V
      (by
        intro i' u w hu hw hcu hcw
        have hadj : G.Adj u w := (isInducedPath_adj_iff hP hu hw).mpr (Or.inl rfl)
        rcases hVc u (List.mem_of_getElem? hu) hcu with rfl | rfl <;>
          rcases hVc w (List.mem_of_getElem? hw) hcw with rfl | rfl
        · exact G.irrefl hadj
        · exact hnrw hadj
        · exact hnrw hadj.symm
        · exact G.irrefl hadj)
      (v := b1) (fun h' => D.xsS _ (hvsx _ (List.mem_toFinset.mp h')) hb1S)
      (fun x hx => (D.xsB x (hvsx x (List.mem_toFinset.mp hx)) b1 hb1B).symm)
    have huw : u ≠ w1 := by
      intro he; rw [he] at hiu; have := nodup_idx hPnd hiu hPl; omega
    have hur : u ≠ r := by
      intro he; rw [he] at hiu; have := nodup_idx hPnd hiu (rfl : (r :: a1 :: R')[0]? = some r); omega
    rcases hmemP u (List.mem_of_getElem? hiu) with rfl | rfl | hu
    · exact hur rfl
    · exact hab1 hadj.symm
    · by_cases hur' : u = r'
      · subst hur'; exact hr'L.2.2 b1 (Or.inl hb1B) hadj.symm
      · exact hR'int u hu hur' huw b1 (by simp [hb1B]) hadj.symm
  · 
    have hL3 : 3 ≤ (r' :: vs.take m ++ [w1]).length := by simp; omega
    have hodd := apex_odd2 D.berge.2 hQ hL3 rfl (last_cons List.getLast?_concat) (z := r)
      (by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
          not_or]
        refine ⟨fun h => hrR (h ▸ hr'R), fun h => hrxs (hvsx r (List.mem_of_mem_take h)), ?_⟩
        intro h; subst h; exact T.rws hw1ws)
      (by
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hx | rfl
        · refine iff_of_true (cadj.mpr ⟨fun h => hrR (h ▸ hr'R), fun h => hrr' h.symm⟩) (Or.inl rfl)
        · have hxr := hrvs x (List.mem_of_mem_take hx)
          refine iff_of_false (fun h => (cadj.mp h).2 hxr.symm) ?_
          rintro (rfl | rfl)
          · exact hr'xs (hvsx _ (List.mem_of_mem_take hx))
          · exact hnrw hxr
        · exact iff_of_true (cadj.mpr ⟨fun h => T.rws (h ▸ hw1ws), fun h => hnrw h.symm⟩)
            (Or.inr rfl))
    obtain ⟨k, hk⟩ := hm
    obtain ⟨k', hk'⟩ := hodd
    simp at hk'
    have := (List.length_take_of_le (by omega : m ≤ vs.length))
    omega
end c2
theorem mainInd [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V}
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G) :
    ∀ (n : ℕ) (xs : List V), xs.length = n → SPGT.IsRightSequence G A C B xs →
      ∀ (r₀ : List V) (a₀ : V), IsStronglyMaximalStaircase G A C B r₀ → r₀.head? = some a₀ →
        ∀ x ∈ xs, G.Adj x a₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro xs hn hxs r₀ a₀ hK ha₀
  by_contra hcon
  push Not at hcon
  obtain ⟨t, x, hxt, hnx, hfirst⟩ := exists_first (fun v => ¬ G.Adj v a₀) hcon
  have htl : t < xs.length := (List.getElem?_eq_some_iff.mp hxt).1
  set ys := xs.take (t + 1) with hys
  have hyslen : ys.length = t + 1 := by simp [hys]; omega
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, r₀.getLast? = some b₀ := by
    cases h : r₀.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp h
      subst this; simp at ha₀
    | some b => exact ⟨b, rfl⟩
  have hyst : ys[t]? = some x := by rw [hys, List.getElem?_take, if_pos (by omega)]; exact hxt
  have D : Ctx G A C B r₀ a₀ b₀ ys t :=
    { berge := hG, hK4 := hK4, prism := hprism, one := h1, two := h2, hK := hK, ha₀ := ha₀,
      hb₀ := hb₀, hxs := rs_take hxs (t + 1), hlen := hyslen
      hbirth := ⟨by omega, ⟨x, hyst, fun h => hnx h.symm⟩, by
        intro j hj y hy
        rw [hys, List.getElem?_take, if_pos (by omega)] at hy
        have := hfirst j hj y hy
        push Not at this
        exact this.symm⟩
      IH := by
        intro r a hr ha
        have htk : ys.take t = xs.take t := by
          rw [hys, List.take_take]; congr 1; omega
        rw [htk]
        exact IH t (by omega) (xs.take t) (by simp; omega) (rs_take hxs t) r a hr ha }
  obtain ⟨r, h', ws, T⟩ := D.getTwo
  exact T.final
end S13E32
open S13E32 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r₀ : List V) (hK : IsStronglyMaximalStaircase G A C B r₀)
    (a₀ : V) (ha₀ : r₀.head? = some a₀)
    (xs : List V) (hxs : SPGT.IsRightSequence G A C B xs) :
    ∀ x ∈ xs, G.Adj x a₀ :=
  S13E32.mainInd hG hK4 hprism h1 h2 xs.length xs rfl hxs r₀ a₀ hK ha₀
