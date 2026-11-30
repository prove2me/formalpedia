-- Prove2me | solution 1 for SPGT.S58.dominance_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:22:04.691074+00:00
-- url     : https://prove2.me/submissions/5782add0-563d-499d-9ef7-91dbb8f78933

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Theorems.hex_b3.hex_c5.Thm_SPGT_S58_lemma_7_1
import Theorems.hex_9d.hex_45.Thm_SPGT_S10_lemma_7_4
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even {G : SimpleGraph V} (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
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
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff hp.2.1, head_iff hq.2.1,
        head_iff hp.2.1, last_iff hq.2.1]
      omega) (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem mem_interior {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ l.tail.dropLast ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq, List.mem_cons]
    rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
    · subst ht; simp [eq_comm]
    · rw [List.concat_eq_append] at ht
      subst ht
      have hl : (x :: (m ++ [y])).getLast? = some y := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [hl]
      simp only [List.dropLast_concat, Option.some.injEq]
      rw [List.nodup_cons, List.nodup_append] at hnd
      simp only [List.mem_append, List.mem_singleton, not_or] at hnd
      constructor
      · intro hv
        refine ⟨Or.inr (List.mem_append_left _ hv), ?_, ?_⟩
        · rintro rfl; exact hnd.1.1 hv
        · rintro rfl; exact hnd.2.2.2 _ hv _ (by simp) rfl
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1.symm h2
        · rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1.symm h3
theorem mem_split {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · rcases List.mem_cons.mp hv with rfl | hv'
    · left; rfl
    · right
      rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
      · subst ht; simp at hv'
      · rw [List.concat_eq_append] at ht
        subst ht
        rw [List.mem_append] at hv'
        rcases hv' with h | h
        · right; simpa using h
        · left; simp at h; subst h
          rw [← List.cons_append, List.getLast?_append]; simp
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section App
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem app_ip (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : IsInducedPath G (R u v) :=
  (hR.1 u v h).1
theorem app_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R v u = (R u v).reverse :=
  (hR.1 u v h).2
theorem app_ne (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R u v ≠ [] :=
  (app_ip hR h).1
theorem app_mem_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {y : V} :
    y ∈ R v u ↔ y ∈ R u v := by
  rw [app_rev hR h, List.mem_reverse]
theorem app_disj (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {y : V} (hy : y ∈ R u v) : y ∉ R w x :=
  hR.2.1 u v w x h1 h2 hne y hy
theorem app_far (hR : IsAppearance J G R) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (a : u ≠ w) (b : u ≠ x) (c : v ≠ w) (d : v ≠ x) {y z : V} (hy : y ∈ R u v)
    (hz : z ∈ R w x) : ¬ G.Adj y z :=
  hR.2.2.1 u v w x h1 h2 a b c d y hy z hz
theorem app_near (hR : IsAppearance J G R) {u v w : W} (h1 : J.Adj u v) (h2 : J.Adj u w)
    (hvw : v ≠ w) {y z : V} (hy : y ∈ R u v) (hz : z ∈ R u w) :
    G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z :=
  hR.2.2.2.1 u v w h1 h2 hvw y hy z hz
theorem app_head_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).head? = (R u v).getLast? := by
  rw [app_rev hR h, List.head?_reverse]
theorem app_last_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).getLast? = (R u v).head? := by
  rw [app_rev hR h, List.getLast?_reverse]
theorem app_memN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R u ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨w, huw, hh⟩
    by_cases hvw : v = w
    · subst hvw; exact hh
    · exfalso
      have hne : s(u, v) ≠ s(u, w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw.ne h
      exact app_disj hR huv huw hne hz (List.mem_of_head? hh)
  · intro hh; exact ⟨v, huv, hh⟩
theorem app_memN' (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ appN J R v ↔ (R u v).getLast? = some z := by
  rw [app_memN hR huv.symm ((app_mem_rev hR huv).mpr hz), app_head_rev hR huv]
end App
def edges (T : List W) : List (W × W) := T.zip T.tail
theorem edges_cons2 (a b : W) (t : List W) : edges (a :: b :: t) = (a, b) :: edges (b :: t) := by
  simp [edges]
theorem edges_single (a : W) : edges [a] = [] := by simp [edges]
theorem edges_nil : edges ([] : List W) = [] := by simp [edges]
theorem trackPath_eq (R : W → W → List V) (T : List W) :
    trackPath R T = (edges T).flatMap (fun e => R e.1 e.2) := rfl
theorem trackPath_cons2 (R : W → W → List V) (a b : W) (t : List W) :
    trackPath R (a :: b :: t) = R a b ++ trackPath R (b :: t) := by
  simp [trackPath_eq, edges_cons2]
theorem trackPath_single (R : W → W → List V) (a : W) : trackPath R [a] = [] := by
  simp [trackPath_eq, edges_single]
theorem mem_trackPath {R : W → W → List V} {T : List W} {v : V} :
    v ∈ trackPath R T ↔ ∃ e ∈ edges T, v ∈ R e.1 e.2 := by
  simp [trackPath_eq, List.mem_flatMap]
theorem edges_mem {T : List W} {e : W × W} (he : e ∈ edges T) : e.1 ∈ T ∧ e.2 ∈ T := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    · rw [edges_cons2, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · have := ih he
        exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
theorem edges_adj {J : SimpleGraph W} {T : List W} (hT : T.IsChain J.Adj) {e : W × W}
    (he : e ∈ edges T) : J.Adj e.1 e.2 := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    · rw [edges_cons2, List.mem_cons] at he
      rw [List.isChain_cons_cons] at hT
      rcases he with rfl | he
      · exact hT.1
      · exact ih hT.2 he
theorem edges_head {T : List W} (hnd : T.Nodup) {c : W} (hc : T.head? = some c) {e : W × W}
    (he : e ∈ edges T) (hce : e.1 = c ∨ e.2 = c) : e.1 = c ∧ T[1]? = some e.2 := by
  rcases T with _ | ⟨a, t⟩
  · simp [edges_nil] at he
  rcases t with _ | ⟨b, t⟩
  · simp [edges_single] at he
  simp only [List.head?_cons, Option.some.injEq] at hc
  subst hc
  rw [edges_cons2, List.mem_cons] at he
  rcases he with rfl | he
  · simp
  · exfalso
    have hm := edges_mem he
    rw [List.nodup_cons] at hnd
    rcases hce with h | h
    · exact hnd.1 (h ▸ hm.1)
    · exact hnd.1 (h ▸ hm.2)
theorem edges_last {T : List W} (hnd : T.Nodup) {c : W} (hc : T.getLast? = some c) {e : W × W}
    (he : e ∈ edges T) (hce : e.1 = c ∨ e.2 = c) : e.2 = c ∧ T.dropLast.getLast? = some e.1 := by
  induction T with
  | nil => simp [edges_nil] at he
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp [edges_single] at he
    rw [edges_cons2, List.mem_cons] at he
    have hc' : (b :: t).getLast? = some c := by
      rw [List.getLast?_cons_cons] at hc; exact hc
    have hcm : c ∈ b :: t := List.mem_of_getLast? hc'
    rw [List.nodup_cons] at hnd
    rcases he with rfl | he
    · 
      rcases hce with h | h
      · simp only at h; subst h; exact absurd hcm hnd.1
      · simp only at h
        subst h
        have ht : t = [] := by
          rcases t with _ | ⟨d, t⟩
          · rfl
          · exfalso
            rw [List.getLast?_cons_cons] at hc'
            have := List.mem_of_getLast? hc'
            rw [List.nodup_cons] at hnd
            exact hnd.2.1 this
        subst ht
        simp
    · have := ih hnd.2 hc' he
      refine ⟨this.1, ?_⟩
      rcases t with _ | ⟨d, t⟩
      · simp [edges_single] at he
      · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp]
        rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp] at this ⊢
        rw [List.getLast?_cons_cons]
        exact this.2
section TrackPath
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem trackPath_head (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) (t : List W) :
    (trackPath R (a :: b :: t)).head? = (R a b).head? := by
  rw [trackPath_cons2, List.head?_append_of_ne_nil _ (app_ne hR hab)]
theorem trackPath_ne (hR : IsAppearance J G R) {T : List W} (hT : T.IsChain J.Adj)
    (h2 : 2 ≤ T.length) : trackPath R T ≠ [] := by
  rcases T with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · rw [trackPath_cons2]
    rw [List.isChain_cons_cons] at hT
    simp [app_ne hR hT.1]
theorem trackPath_last (hR : IsAppearance J G R) :
    ∀ {T : List W}, T.IsChain J.Adj → 2 ≤ T.length → ∀ {p c : W}, T.getLast? = some c →
      T.dropLast.getLast? = some p → (trackPath R T).getLast? = (R p c).getLast?
  | [], _, h2, _, _, _, _ => by simp at h2
  | [_], _, h2, _, _, _, _ => by simp at h2
  | [a, b], _, _, p, c, hc, hp => by
    simp at hc hp; subst hc; subst hp
    rw [trackPath_cons2, trackPath_single, List.append_nil]
  | a :: b :: d :: t, hT, _, p, c, hc, hp => by
    rw [List.isChain_cons_cons] at hT
    rw [trackPath_cons2, List.getLast?_append_of_ne_nil _ (trackPath_ne hR hT.2 (by simp))]
    apply trackPath_last hR hT.2 (by simp)
    · rw [List.getLast?_cons_cons] at hc; exact hc
    · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp,
        show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp, List.getLast?_cons_cons] at hp
      rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp]
      exact hp
theorem trackPath_len (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    ∀ {T : List W}, T.IsChain J.Adj → 2 ≤ T.length → ∀ {a c : W}, T.head? = some a →
      T.getLast? = some c → ((trackPath R T).length : ZMod 2) = col a + col c
  | [], _, h2, _, _, _, _ => by simp at h2
  | [_], _, h2, _, _, _, _ => by simp at h2
  | [a, b], hT, _, x, c, hx, hc => by
    simp at hx hc; subst hx; subst hc
    rw [List.isChain_cons_cons] at hT
    rw [trackPath_cons2, trackPath_single, List.append_nil, hcol _ _ hT.1]
  | a :: b :: d :: t, hT, _, x, c, hx, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    rw [List.isChain_cons_cons] at hT
    have hc' : (b :: d :: t).getLast? = some c := by rw [List.getLast?_cons_cons] at hc; exact hc
    have ih := trackPath_len hR col hcol hT.2 (by simp) (a := b) (by simp) hc'
    have h1 := hcol _ _ hT.1
    have h0 : col b + col b = 0 := CharTwo.add_self_eq_zero _
    rw [trackPath_cons2, List.length_append, Nat.cast_add, ih, ← h1]
    linear_combination h0
theorem trackPath_ip (hR : IsAppearance J G R) :
    ∀ {T : List W}, IsTrackIn J T → 2 ≤ T.length → IsInducedPath G (trackPath R T)
  | [], _, h2 => by simp at h2
  | [_], _, h2 => by simp at h2
  | [a, b], hT, _ => by
    rw [trackPath_cons2, trackPath_single, List.append_nil]
    exact app_ip hR (List.isChain_cons_cons.mp hT.2.2).1
  | a :: b :: d :: t, hT, _ => by
    obtain ⟨-, hnd, hch⟩ := hT
    rw [List.isChain_cons_cons] at hch
    have hT' : IsTrackIn J (b :: d :: t) := ⟨by simp, (List.nodup_cons.mp hnd).2, hch.2⟩
    have hQ := trackPath_ip hR hT' (by simp)
    have hab := hch.1
    have hbd := (List.isChain_cons_cons.mp hch.2).1
    rw [trackPath_cons2]
    have hnd' := List.nodup_cons.mp hnd
    have hnd'' := List.nodup_cons.mp hnd'.2
    have hloc : ∀ y ∈ trackPath R (b :: d :: t), y ∈ R b d ∨
        ∃ e ∈ edges (d :: t), y ∈ R e.1 e.2 ∧ e.1 ≠ a ∧ e.2 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ b ∧
          J.Adj e.1 e.2 := by
      intro y hy
      rw [trackPath_cons2, List.mem_append] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · right
        obtain ⟨e, he, hye⟩ := mem_trackPath.mp hy
        have hm := edges_mem he
        refine ⟨e, he, hye, ?_, ?_, ?_, ?_, edges_adj (List.isChain_cons_cons.mp hch.2).2 he⟩
        · rintro h; rw [h] at hm; exact hnd'.1 (List.mem_cons_of_mem _ hm.1)
        · rintro h; rw [h] at hm; exact hnd'.1 (List.mem_cons_of_mem _ hm.2)
        · rintro h; rw [h] at hm; exact hnd''.1 hm.1
        · rintro h; rw [h] at hm; exact hnd''.1 hm.2
    have had : a ≠ d := fun h => hnd'.1 (by simp [h])
    apply ip_append (app_ip hR hab) hQ
    · intro x hx hxQ
      rcases hloc x hxQ with h | ⟨e, -, hye, h1, h2, -, -, he⟩
      · refine app_disj hR hab hbd ?_ hx h
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
        · exact hab.ne (h ▸ rfl) |>.elim
        · exact had h
      · refine app_disj hR hab he ?_ hx hye
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
        · exact h1 h.symm
        · exact h2 h.symm
    · intro x hx y hy
      rw [trackPath_head hR hbd]
      rcases hloc y hy with h | ⟨e, -, hye, h1, h2, h3, h4, he⟩
      · have hx' : x ∈ R b a := (app_mem_rev hR hab).mpr hx
        rw [app_near hR hab.symm hbd had hx' h, app_head_rev hR hab]
      · constructor
        · intro hadj
          exact absurd hadj (app_far hR hab he (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) (Ne.symm h4) hx hye)
        · rintro ⟨-, hh⟩
          exfalso
          refine app_disj hR hbd he ?_ (List.mem_of_head? hh) hye
          intro hs; rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, -⟩
          · exact h3 h.symm
          · exact h4 h.symm
end TrackPath
theorem exists_last_edge : ∀ {T : List W}, 2 ≤ T.length → ∀ {c : W}, T.getLast? = some c →
    ∃ p, T.dropLast.getLast? = some p ∧ (p, c) ∈ edges T
  | [], h2, _, _ => by simp at h2
  | [_], h2, _, _ => by simp at h2
  | [a, b], _, c, hc => by
    simp at hc; subst hc; exact ⟨a, by simp, by simp [edges_cons2]⟩
  | a :: b :: d :: t, _, c, hc => by
    rw [List.getLast?_cons_cons] at hc
    obtain ⟨p, hp, he⟩ := exists_last_edge (T := b :: d :: t) (by simp) hc
    refine ⟨p, ?_, ?_⟩
    · rw [show (a :: b :: d :: t).dropLast = a :: (b :: d :: t).dropLast by simp,
        show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp, List.getLast?_cons_cons]
      rw [show (b :: d :: t).dropLast = b :: (d :: t).dropLast by simp] at hp
      exact hp
    · rw [edges_cons2]; exact List.mem_cons_of_mem _ he
theorem track_cons2 {T : List W} (h2 : 2 ≤ T.length) {c : W} (hc : T.head? = some c) :
    ∃ s t, T = c :: s :: t := by
  rcases T with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · simp at hc; subst hc; exact ⟨b, t, rfl⟩
section Prism
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem tracks_prism (hR : IsAppearance J G R) {c₁ c₂ : W} (T : Fin 3 → List W)
    (hT : ∀ i, IsTrackIn J (T i)) (h2 : ∀ i, 2 ≤ (T i).length)
    (hh : ∀ i, (T i).head? = some c₁) (hl : ∀ i, (T i).getLast? = some c₂)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ T i, z ∈ T j → z = c₁ ∨ z = c₂)
    (hsec : ∀ i j, i ≠ j → (T i)[1]? ≠ (T j)[1]?)
    (hlen : ∀ i, 2 ≤ (trackPath R (T i)).length) :
    IsPrism G (fun i => trackPath R (T i)) := by
  have hedge : ∀ i j, i ≠ j → ∀ e ∈ edges (T i), ∀ e' ∈ edges (T j),
      s(e.1, e.2) ≠ s(e'.1, e'.2) := by
    intro i j hij e he e' he' hs
    have hm := edges_mem he
    have hm' := edges_mem he'
    have hadj := edges_adj (hT i).2.2 he
    have hadj' := edges_adj (hT j).2.2 he'
    have hin : ∀ z, (z = e.1 ∨ z = e.2) → z ∈ T j := by
      intro z hz
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with rfl | rfl
      · rw [h1]; exact hm'.1
      · rw [h2]; exact hm'.2
      · rw [h1]; exact hm'.2
      · rw [h2]; exact hm'.1
    have hc1 : e.1 = c₁ ∨ e.2 = c₁ := by
      rcases hdisj i j hij _ hm.1 (hin _ (Or.inl rfl)) with h | h
      · exact Or.inl h
      · rcases hdisj i j hij _ hm.2 (hin _ (Or.inr rfl)) with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) hadj.ne
    obtain ⟨he1, hsi⟩ := edges_head (hT i).2.1 (hh i) he hc1
    have he2 : e.2 = c₂ := by
      rcases hdisj i j hij _ hm.2 (hin _ (Or.inr rfl)) with h | h
      · exact absurd (he1.trans h.symm) hadj.ne
      · exact h
    have hc1' : e'.1 = c₁ ∨ e'.2 = c₁ := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (h1.symm.trans he1)
      · exact Or.inr (h1.symm.trans he1)
    obtain ⟨he1', hsj⟩ := edges_head (hT j).2.1 (hh j) he' hc1'
    have he2' : e'.2 = c₂ := by
      rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.symm.trans he2
      · exact absurd (he1'.symm.trans (h2.symm.trans he2)) (by rw [← he1, ← he2]; exact hadj.ne)
    exact hsec i j hij (by rw [hsi, hsj, he2, he2'])
  refine ⟨fun i => ⟨trackPath_ip hR (hT i) (h2 i), hlen i⟩, ?_, ?_⟩
  · intro i j hij x hx hx'
    obtain ⟨e, he, hxe⟩ := mem_trackPath.mp hx
    obtain ⟨e', he', hxe'⟩ := mem_trackPath.mp hx'
    exact app_disj hR (edges_adj (hT i).2.2 he) (edges_adj (hT j).2.2 he')
      (hedge i j hij e he e' he') hxe hxe'
  · intro i j hij x hx y hy
    obtain ⟨si, ti, hTi⟩ := track_cons2 (h2 i) (hh i)
    obtain ⟨sj, tj, hTj⟩ := track_cons2 (h2 j) (hh j)
    obtain ⟨pi, hpi, hlei⟩ := exists_last_edge (h2 i) (hl i)
    obtain ⟨pj, hpj, hlej⟩ := exists_last_edge (h2 j) (hl j)
    have hfi : (c₁, si) ∈ edges (T i) := by rw [hTi, edges_cons2]; exact List.mem_cons_self
    have hfj : (c₁, sj) ∈ edges (T j) := by rw [hTj, edges_cons2]; exact List.mem_cons_self
    have hadi := edges_adj (hT i).2.2 hfi
    have hadj' := edges_adj (hT j).2.2 hfj
    have hapi := edges_adj (hT i).2.2 hlei
    have hapj := edges_adj (hT j).2.2 hlej
    have hheadi : (trackPath R (T i)).head? = (R c₁ si).head? := by
      rw [hTi]; exact trackPath_head hR hadi ti
    have hheadj : (trackPath R (T j)).head? = (R c₁ sj).head? := by
      rw [hTj]; exact trackPath_head hR hadj' tj
    have hlasti : (trackPath R (T i)).getLast? = (R pi c₂).getLast? :=
      trackPath_last hR (hT i).2.2 (h2 i) (hl i) hpi
    have hlastj : (trackPath R (T j)).getLast? = (R pj c₂).getLast? :=
      trackPath_last hR (hT j).2.2 (h2 j) (hl j) hpj
    have hsij : si ≠ sj := by
      intro h; apply hsec i j hij; rw [hTi, hTj, h]; rfl
    have hpij : pi ≠ pj := by
      intro h
      have hpm : pi ∈ T i := (edges_mem hlei).1
      have hpm' : pi ∈ T j := h ▸ (edges_mem hlej).1
      rcases hdisj i j hij pi hpm hpm' with h1 | h1
      · have := (edges_head (hT i).2.1 (hh i) hlei (Or.inl h1)).2
        have h' := (edges_head (hT j).2.1 (hh j) hlej (Or.inl (h ▸ h1))).2
        exact hsec i j hij (this.trans h'.symm)
      · exact hapi.ne h1
    obtain ⟨e, he, hxe⟩ := mem_trackPath.mp hx
    obtain ⟨e', he', hye⟩ := mem_trackPath.mp hy
    have hne := hedge i j hij e he e' he'
    have hae := edges_adj (hT i).2.2 he
    have hae' := edges_adj (hT j).2.2 he'
    simp only
    rw [hheadi, hheadj, hlasti, hlastj]
    constructor
    · intro hxy
      have hshare : e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2 := by
        by_contra hc
        push Not at hc
        exact app_far hR hae hae' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hxe hye hxy
      have hw : ∃ w, (w = e.1 ∨ w = e.2) ∧ (w = e'.1 ∨ w = e'.2) := by
        rcases hshare with h | h | h | h
        · exact ⟨_, Or.inl rfl, Or.inl h⟩
        · exact ⟨_, Or.inl rfl, Or.inr h⟩
        · exact ⟨_, Or.inr rfl, Or.inl h⟩
        · exact ⟨_, Or.inr rfl, Or.inr h⟩
      obtain ⟨w, hw1, hw2⟩ := hw
      have hwi : w ∈ T i := by rcases hw1 with rfl | rfl; exacts [(edges_mem he).1, (edges_mem he).2]
      have hwj : w ∈ T j := by rcases hw2 with rfl | rfl; exacts [(edges_mem he').1, (edges_mem he').2]
      rcases hdisj i j hij w hwi hwj with rfl | rfl
      · left
        obtain ⟨h1, h1s⟩ := edges_head (hT i).2.1 (hh i) he (by rcases hw1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        obtain ⟨h1', h1s'⟩ := edges_head (hT j).2.1 (hh j) he' (by rcases hw2 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        have hes : e.2 = si := by rw [hTi] at h1s; simpa using h1s.symm
        have hes' : e'.2 = sj := by rw [hTj] at h1s'; simpa using h1s'.symm
        have hx' : x ∈ R w si := by rw [← h1, ← hes]; exact hxe
        have hy' : y ∈ R w sj := by rw [← h1', ← hes']; exact hye
        exact (app_near hR hadi hadj' hsij hx' hy').mp hxy
      · right
        obtain ⟨h1, h1p⟩ := edges_last (hT i).2.1 (hl i) he (by rcases hw1 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        obtain ⟨h1', h1p'⟩ := edges_last (hT j).2.1 (hl j) he' (by rcases hw2 with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
        have hep : e.1 = pi := by rw [hpi] at h1p; simpa using h1p.symm
        have hep' : e'.1 = pj := by rw [hpj] at h1p'; simpa using h1p'.symm
        have hx' : x ∈ R w pi := (app_mem_rev hR hapi).mpr (by rw [← h1, ← hep]; exact hxe)
        have hy' : y ∈ R w pj := (app_mem_rev hR hapj).mpr (by rw [← h1', ← hep']; exact hye)
        have := (app_near hR hapi.symm hapj.symm hpij hx' hy').mp hxy
        rw [app_head_rev hR hapi, app_head_rev hR hapj] at this
        exact this
    · rintro (⟨hx1, hy1⟩ | ⟨hx1, hy1⟩)
      · exact (app_near hR hadi hadj' hsij (List.mem_of_head? hx1) (List.mem_of_head? hy1)).mpr
          ⟨hx1, hy1⟩
      · have hx' : x ∈ R c₂ pi := (app_mem_rev hR hapi).mpr (List.mem_of_getLast? hx1)
        have hy' : y ∈ R c₂ pj := (app_mem_rev hR hapj).mpr (List.mem_of_getLast? hy1)
        rw [app_near hR hapi.symm hapj.symm hpij hx' hy', app_head_rev hR hapi,
          app_head_rev hR hapj]
        exact ⟨hx1, hy1⟩
end Prism
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
theorem three_nbrs {J : SimpleGraph W} [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (c a b : W)
    (ha : a ≠ c) (hb : b ≠ c) : ∃ x, J.Adj c x ∧ x ≠ a ∧ x ≠ b := by
  classical
  let S : Finset W := {a, b}
  have hS : S.card ≤ 2 := Finset.card_le_two
  have hconn := hJ.2 S hS
  have : ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, c} := by
      intro w _
      by_cases h1 : w = a
      · simp [h1]
      · by_cases h2 : w = b
        · simp [h2]
        · simp [hno w h1 h2]
    have := Finset.card_le_card hsub
    have h3 : ({a, b, c} : Finset W).card ≤ 3 := Finset.card_le_three
    have h4 := hJ.1
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hwa, hwb, hwc⟩ := this
  have hcS : c ∈ ((↑S : Set W)ᶜ) := by simp [S, ha.symm, hb.symm]
  have hwS : w ∈ ((↑S : Set W)ᶜ) := by simp [S, hwa, hwb]
  obtain ⟨p⟩ := hconn.preconnected ⟨c, hcS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact (hwc rfl).elim
  | cons h q =>
    rename_i x
    have hx := x.2
    simp only [S, Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    exact ⟨x.1, h, hx.1, hx.2⟩
theorem two_of_three [Finite V] {s : Set V} (hs : s.ncard ≤ 1) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (x ∉ s ∧ y ∉ s) ∨ (x ∉ s ∧ z ∉ s) ∨ (y ∉ s ∧ z ∉ s) := by
  rw [Set.ncard_le_one_iff (Set.toFinite s)] at hs
  by_cases hx : x ∈ s
  · right; right
    exact ⟨fun hy => hxy (hs hx hy), fun hz => hxz (hs hx hz)⟩
  · by_cases hy : y ∈ s
    · right; left; exact ⟨hx, fun hz => hyz (hs hy hz)⟩
    · left; exact ⟨hx, hy⟩
theorem head_ne_last {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length) {x : V}
    (h1 : l.head? = some x) (h2' : l.getLast? = some x) : False := by
  rcases l with _ | ⟨a, t⟩
  · simp at h2
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · simp at h2
    · rw [List.getLast?_cons_cons] at h2'
      have := List.mem_of_getLast? h2'
      exact (List.nodup_cons.mp hnd).1 this
theorem major_not_mem {G : SimpleGraph V} {P : Fin 3 → List V} (hP : IsPrism G P)
    (h3 : ∀ i, 3 ≤ (P i).length) {a b : Fin 3 → V} (ha : ∀ i, (P i).head? = some (a i))
    (hb : ∀ i, (P i).getLast? = some (b i)) {y : V} (hy : SPGT.S10.IsMajor G a b y) (i : Fin 3) :
    y ∉ P i := by
  intro hyi
  obtain ⟨⟨j, j', hjj, hj, hj'⟩, ⟨l, l', hll, hl, hl'⟩⟩ := hy
  have hnd : ∀ k, (P k).Nodup := fun k => (hP.1 k).1.2.1
  have key : ∀ k, k ≠ i → ∀ x, x ∈ P k → G.Adj y x → ((P i).head? = some y ∧ (P k).head? = some x) ∨
      ((P i).getLast? = some y ∧ (P k).getLast? = some x) := by
    intro k hk x hx hadj
    exact (hP.2.2 i k (Ne.symm hk) y hyi x hx).mp hadj
  have hA : (P i).head? = some y := by
    have : ∃ k, k ≠ i ∧ G.Adj y (a k) := by
      by_cases h : j = i
      · exact ⟨j', fun h' => hjj (h.trans h'.symm), hj'⟩
      · exact ⟨j, h, hj⟩
    obtain ⟨k, hk, hadj⟩ := this
    rcases key k hk (a k) (List.mem_of_head? (ha k)) hadj with h | h
    · exact h.1
    · exfalso; exact head_ne_last (hnd k) (by have := h3 k; omega) (ha k) h.2
  have hB : (P i).getLast? = some y := by
    have : ∃ k, k ≠ i ∧ G.Adj y (b k) := by
      by_cases h : l = i
      · exact ⟨l', fun h' => hll (h.trans h'.symm), hl'⟩
      · exact ⟨l, h, hl⟩
    obtain ⟨k, hk, hadj⟩ := this
    rcases key k hk (b k) (List.mem_of_getLast? (hb k)) hadj with h | h
    · exfalso; exact head_ne_last (hnd k) (by have := h3 k; omega) h.2 (hb k)
    · exact h.1
  exact head_ne_last (hnd i) (by have := h3 i; omega) hA hB
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
def GoodTracks {J : SimpleGraph W} (c₁ c₂ : W) (T : Fin 3 → List W) : Prop :=
  (∀ i, IsTrackIn J (T i) ∧ 2 ≤ (T i).length ∧ (T i).head? = some c₁ ∧
      (T i).getLast? = some c₂) ∧
    (∀ i j, i ≠ j → ∀ z ∈ T i, z ∈ T j → z = c₁ ∨ z = c₂) ∧
    (∀ i j, i ≠ j → (T i)[1]? ≠ (T j)[1]?) ∧ T 0 = [c₁, c₂]
theorem tracks_via [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    {c₁ c₂ x₁ x₂ : W} (hc : J.Adj c₁ c₂) (h1 : J.Adj c₁ x₁) (h2 : J.Adj c₁ x₂) (hx : x₁ ≠ x₂)
    (hx1 : x₁ ≠ c₂) (hx2 : x₂ ≠ c₂) :
    ∃ T : Fin 3 → List W, GoodTracks (J := J) c₁ c₂ T ∧ (T 1)[1]? = some x₁ ∧
      (T 2)[1]? = some x₂ := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hh₁, hh₂, hs₁, hs₂, hl₁, hl₂, hd⟩ :=
    SPGT.S58.lemma_7_1 J hJ c₁ c₂ x₁ x₂ hc h1 h2 hx hx1 hx2
  let T : Fin 3 → List W := ![[c₁, c₂], T₁, T₂]
  have hlen : ∀ (L : List W) (x : W), L[1]? = some x → 2 ≤ L.length := by
    intro L x h
    rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h ⊢
  have h0 : IsTrackIn J [c₁, c₂] := ⟨by simp, by simp [hc.ne], by simp [hc]⟩
  refine ⟨T, ⟨?_, ?_, ?_, rfl⟩, hs₁, hs₂⟩
  · intro i
    fin_cases i
    · exact ⟨h0, by simp [T], by simp [T], by simp [T]⟩
    · exact ⟨hT₁, hlen _ _ hs₁, hh₁, hl₁⟩
    · exact ⟨hT₂, hlen _ _ hs₂, hh₂, hl₂⟩
  · intro i j hij z hz hz'
    fin_cases i <;> fin_cases j <;> simp [T] at hij hz hz' ⊢
    · rcases hz with rfl | rfl <;> simp
    · rcases hz with rfl | rfl <;> simp
    · rcases hz' with rfl | rfl <;> simp
    · exact hd z hz hz'
    · rcases hz' with rfl | rfl <;> simp
    · rcases (hd z hz' hz) with h | h <;> simp [h]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [T, hs₁, hs₂] at hij ⊢
    · exact Ne.symm hx1
    · exact Ne.symm hx2
    · exact hx1
    · exact hx
    · exact hx2
    · exact Ne.symm hx
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem odd_of_zmod {n m : ℕ} (h : (n : ZMod 2) = (m : ZMod 2)) (hm : Odd m) : Odd n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.odd_iff] at hm ⊢
  omega
theorem trackPath_two (hR : IsAppearance J G R) {T : List W} (hT : IsTrackIn J T)
    (h2 : 2 ≤ T.length) {c₁ c₂ : W} (hh : T.head? = some c₁) (hl : T.getLast? = some c₂)
    (hs : T[1]? ≠ some c₂) : 2 ≤ (trackPath R T).length := by
  obtain ⟨s, t, rfl⟩ := track_cons2 h2 hh
  rcases t with _ | ⟨d, t⟩
  · simp at hl hs; exact absurd hl hs
  · rw [trackPath_cons2, List.length_append]
    have hch := hT.2.2
    rw [List.isChain_cons_cons] at hch
    have h1 : 1 ≤ (R c₁ s).length := List.length_pos_iff.mpr (app_ne hR hch.1)
    have h2' : 1 ≤ (trackPath R (s :: d :: t)).length :=
      List.length_pos_iff.mpr (trackPath_ne hR hch.2 (by simp))
    omega
theorem prism_of_tracks (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (h3 : 3 ≤ (R c₁ c₂).length) (hodd : Odd (R c₁ c₂).length) :
    IsPrism G (fun i => trackPath R (T i)) ∧
      ∀ i, 3 ≤ (trackPath R (T i)).length ∧ Odd (trackPath R (T i)).length := by
  obtain ⟨hT1, hdisj, hsec, hT0⟩ := hT
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have h0 : trackPath R (T 0) = R c₁ c₂ := by
    rw [hT0, trackPath_cons2, trackPath_single, List.append_nil]
  have hodd' : ∀ i, Odd (trackPath R (T i)).length := by
    intro i
    obtain ⟨hTi, h2, hh, hl⟩ := hT1 i
    apply odd_of_zmod _ hodd
    rw [trackPath_len hR col hcol hTi.2.2 h2 hh hl, hcol _ _ (by
      have := hT1 0; rw [hT0] at this; exact (List.isChain_cons_cons.mp this.1.2.2).1)]
  have hlen2 : ∀ i, 2 ≤ (trackPath R (T i)).length := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [h0]; omega
    · obtain ⟨hTi, h2, hh, hl⟩ := hT1 i
      apply trackPath_two hR hTi h2 hh hl
      have := hsec i 0 hi
      rw [hT0] at this
      simpa using this
  refine ⟨tracks_prism hR T (fun i => (hT1 i).1) (fun i => (hT1 i).2.1) (fun i => (hT1 i).2.2.1)
    (fun i => (hT1 i).2.2.2) hdisj hsec hlen2, fun i => ⟨?_, hodd' i⟩⟩
  have := hlen2 i
  have := hodd' i
  rcases this with ⟨k, hk⟩
  omega
theorem dom_two [Fintype V] {y : V} {N : Set V}
    (hd : {x | x ∈ N ∧ ¬ G.Adj y x}.ncard ≤ 1) {a : Fin 3 → V} (ha : ∀ i, a i ∈ N)
    (hinj : ∀ i j, i ≠ j → a i ≠ a j) : ∃ i j, i ≠ j ∧ G.Adj y (a i) ∧ G.Adj y (a j) := by
  rcases two_of_three hd (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 1 2 (by decide)) with
    h | h | h
  · refine ⟨0, 1, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 0, hc⟩
    · by_contra hc; exact h.2 ⟨ha 1, hc⟩
  · refine ⟨0, 2, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 0, hc⟩
    · by_contra hc; exact h.2 ⟨ha 2, hc⟩
  · refine ⟨1, 2, by decide, ?_, ?_⟩
    · by_contra hc; exact h.1 ⟨ha 1, hc⟩
    · by_contra hc; exact h.2 ⟨ha 2, hc⟩
theorem prism_ends (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (i : Fin 3) :
    (∃ s, J.Adj c₁ s ∧ (T i)[1]? = some s ∧
        (trackPath R (T i)).head? = (R c₁ s).head?) ∧
      (∃ p, J.Adj p c₂ ∧ (trackPath R (T i)).getLast? = (R p c₂).getLast?) := by
  obtain ⟨hTi, h2, hh, hl⟩ := hT.1 i
  constructor
  · obtain ⟨s, t, hst⟩ := track_cons2 h2 hh
    have hch := hTi.2.2
    rw [hst, List.isChain_cons_cons] at hch
    refine ⟨s, hch.1, by rw [hst]; rfl, ?_⟩
    rw [hst]; exact trackPath_head hR hch.1 t
  · obtain ⟨p, hp, hpe⟩ := exists_last_edge h2 hl
    exact ⟨p, edges_adj hTi.2.2 hpe, trackPath_last hR hTi.2.2 h2 hl hp⟩
end
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem appN_head_mem (hR : IsAppearance J G R) {c x : W} (h : J.Adj c x) {v : V}
    (hv : (R c x).head? = some v) : v ∈ appN J R c := ⟨x, h, hv⟩
theorem prism_data (hR : IsAppearance J G R) {c₁ c₂ : W} {T : Fin 3 → List W}
    (hT : GoodTracks (J := J) c₁ c₂ T) (h3 : 3 ≤ (R c₁ c₂).length)
    (hodd : Odd (R c₁ c₂).length) :
    ∃ a b : Fin 3 → V, IsPrism G (fun i => trackPath R (T i)) ∧
      (∀ i, 3 ≤ (trackPath R (T i)).length ∧ Odd (trackPath R (T i)).length) ∧
      (∀ i, (trackPath R (T i)).head? = some (a i)) ∧
      (∀ i, (trackPath R (T i)).getLast? = some (b i)) ∧
      (∀ i, a i ∈ appN J R c₁) ∧ (∀ i, b i ∈ appN J R c₂) ∧
      (∀ i j, i ≠ j → a i ≠ a j) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
      (∀ i s, (T i)[1]? = some s → (R c₁ s).head? = some (a i)) := by
  obtain ⟨hP, hlen⟩ := prism_of_tracks hR hT h3 hodd
  have hne : ∀ i, trackPath R (T i) ≠ [] := fun i => (hP.1 i).1.1
  refine ⟨fun i => (trackPath R (T i)).head (hne i), fun i => (trackPath R (T i)).getLast (hne i),
    hP, hlen, fun i => List.head?_eq_some_head _, fun i => List.getLast?_eq_some_getLast _, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨s, hs, -, hh⟩, -⟩ := prism_ends hR hT i
    exact appN_head_mem hR hs (by rw [← hh]; exact List.head?_eq_some_head _)
  · intro i
    obtain ⟨-, ⟨p, hp, hl⟩⟩ := prism_ends hR hT i
    exact appN_head_mem hR hp.symm (by rw [app_head_rev hR hp, ← hl]; exact List.getLast?_eq_some_getLast _)
  · intro i j hij h
    simp only at h
    have hm : (trackPath R (T i)).head (hne i) ∈ trackPath R (T j) := by
      rw [h]; exact List.head_mem _
    exact hP.2.1 i j hij _ (List.head_mem _) hm
  · intro i j hij h
    simp only at h
    have hm : (trackPath R (T i)).getLast (hne i) ∈ trackPath R (T j) := by
      rw [h]; exact List.getLast_mem _
    exact hP.2.1 i j hij _ (List.getLast_mem _) hm
  · intro i s hs
    obtain ⟨⟨s', hs', hs'', hh⟩, -⟩ := prism_ends hR hT i
    rw [hs] at hs''
    simp only [Option.some.injEq] at hs''
    subst hs''
    rw [← hh]; exact List.head?_eq_some_head _
theorem dominant_major (hR : IsAppearance J G R) {c₁ c₂ : W} {y : V}
    (hy : IsDominant J G R c₁ c₂ y) {a b : Fin 3 → V} (ha : ∀ i, a i ∈ appN J R c₁)
    (hb : ∀ i, b i ∈ appN J R c₂) (hai : ∀ i j, i ≠ j → a i ≠ a j)
    (hbi : ∀ i j, i ≠ j → b i ≠ b j) : SPGT.S10.IsMajor G a b y := by
  obtain ⟨i, j, hij, h1, h2⟩ := dom_two hy.1 ha hai
  obtain ⟨k, l, hkl, h3, h4⟩ := dom_two hy.2 hb hbi
  exact ⟨⟨i, j, hij, h1, h2⟩, ⟨k, l, hkl, h3, h4⟩⟩
theorem fin3_meet : ∀ i j iu iw : Fin 3, i ≠ j → iu ≠ iw → i = iu ∨ i = iw ∨ j = iu ∨ j = iw := by
  decide
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R R' : W → W → List V}
theorem flatMap_agree {e : Sym2 W} (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ e → R' u v = R u v) :
    ∀ l : List (W × W), (∀ p ∈ l, J.Adj p.1 p.2 ∧ s(p.1, p.2) ≠ e) →
      l.flatMap (fun p => R' p.1 p.2) = l.flatMap (fun p => R p.1 p.2)
  | [], _ => rfl
  | p :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, flatMap_agree hagree l (fun q hq => h q (by simp [hq])),
      hagree _ _ (h p (by simp)).1 (h p (by simp)).2]
theorem trackPath_agree {e : Sym2 W} (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ e → R' u v = R u v)
    {T : List W} (hT : T.IsChain J.Adj) (hno : ∀ p ∈ edges T, s(p.1, p.2) ≠ e) :
    trackPath R' T = trackPath R T := by
  rw [trackPath_eq, trackPath_eq]
  exact flatMap_agree hagree _ (fun p hp => ⟨edges_adj hT hp, hno p hp⟩)
theorem odd_even_sub {n : ℕ} (h : Odd n) : Even (n - 1) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
theorem side_transfer [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (hG : IsBerge G) (hJ : IsThreeConn J) (hR : IsAppearance J G R) (hR' : IsAppearance J G R')
    {e : Sym2 W} (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ e → R' u v = R u v)
    {c₁ c₂ : W} (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hodd' : Odd (R' c₁ c₂).length) (h3' : 3 ≤ (R' c₁ c₂).length)
    (hend : s(c₁, c₂) = e →
      (R' c₁ c₂).getLast? = (R c₁ c₂).getLast? ∨ (R' c₁ c₂).head? = (R c₁ c₂).head?)
    {y : V} (hy : IsDominant J G R c₁ c₂ y) :
    {x | x ∈ appN J R' c₁ ∧ ¬ G.Adj y x}.ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  intro u w hu hw
  by_contra huw
  obtain ⟨⟨xu, hxu, hhu⟩, hnu⟩ := hu
  obtain ⟨⟨xw, hxw, hhw⟩, hnw⟩ := hw
  have hxuw : xu ≠ xw := by
    rintro rfl; rw [hhu] at hhw; exact huw (Option.some_inj.mp hhw)
  have hsel : ∃ x₁ x₂, J.Adj c₁ x₁ ∧ J.Adj c₁ x₂ ∧ x₁ ≠ x₂ ∧ x₁ ≠ c₂ ∧ x₂ ≠ c₂ ∧
      ∀ z, (z = u ∨ z = w) → (R' c₁ c₂).head? = some z ∨ (R' c₁ x₁).head? = some z ∨
        (R' c₁ x₂).head? = some z := by
    by_cases hu2 : xu = c₂
    · subst hu2
      have hw2 : xw ≠ xu := Ne.symm hxuw
      obtain ⟨x, hx, hx1, hx2⟩ := three_nbrs hJ c₁ xu xw hxu.ne.symm hxw.ne.symm
      refine ⟨xw, x, hxw, hx, Ne.symm hx2, hw2, hx1, ?_⟩
      rintro z (rfl | rfl)
      · exact Or.inl hhu
      · exact Or.inr (Or.inl hhw)
    · by_cases hw2 : xw = c₂
      · subst hw2
        obtain ⟨x, hx, hx1, hx2⟩ := three_nbrs hJ c₁ xw xu hxw.ne.symm hxu.ne.symm
        refine ⟨xu, x, hxu, hx, Ne.symm hx2, hu2, hx1, ?_⟩
        rintro z (rfl | rfl)
        · exact Or.inr (Or.inl hhu)
        · exact Or.inl hhw
      · refine ⟨xu, xw, hxu, hxw, hxuw, hu2, hw2, ?_⟩
        rintro z (rfl | rfl)
        · exact Or.inr (Or.inl hhu)
        · exact Or.inr (Or.inr hhw)
  obtain ⟨x₁, x₂, h1, h2, hx, hx1, hx2, hz⟩ := hsel
  obtain ⟨T, hT, hT1, hT2⟩ := tracks_via hJ hc h1 h2 hx hx1 hx2
  obtain ⟨a, b, hP, hlen, ha, hb, haN, hbN, hai, hbi, hsec⟩ := prism_data hR hT h3 hodd
  obtain ⟨a', b', hP', hlen', ha', hb', -, -, -, -, hsec'⟩ := prism_data hR' hT h3' hodd'
  have hT0 : (T 0)[1]? = some c₂ := by rw [hT.2.2.2]; rfl
  have hA : ∀ z, (z = u ∨ z = w) → ∃ i, a' i = z := by
    intro z hzz
    rcases hz z hzz with h | h | h
    · exact ⟨0, Option.some_inj.mp ((hsec' 0 c₂ hT0).symm.trans h)⟩
    · exact ⟨1, Option.some_inj.mp ((hsec' 1 x₁ hT1).symm.trans h)⟩
    · exact ⟨2, Option.some_inj.mp ((hsec' 2 x₂ hT2).symm.trans h)⟩
  obtain ⟨iu, hiu⟩ := hA u (Or.inl rfl)
  obtain ⟨iw, hiw⟩ := hA w (Or.inr rfl)
  have hiuw : iu ≠ iw := by rintro rfl; exact huw (hiu.symm.trans hiw)
  suffices hsuff : ∃ i j, i ≠ j ∧ G.Adj y (a' i) ∧ G.Adj y (a' j) by
    obtain ⟨i, j, hij, hi, hj⟩ := hsuff
    rcases fin3_meet i j iu iw hij hiuw with rfl | rfl | rfl | rfl
    · exact hnu (hiu ▸ hi)
    · exact hnw (hiw ▸ hi)
    · exact hnu (hiu ▸ hj)
    · exact hnw (hiw ▸ hj)
  have hmaj : SPGT.S10.IsMajor G a b y := dominant_major hR hy haN hbN hai hbi
  have hsecond : ∀ i, ∃ s, J.Adj c₁ s ∧ (T i)[1]? = some s := by
    intro i
    obtain ⟨⟨s, hs, hs1, -⟩, -⟩ := prism_ends hR hT i
    exact ⟨s, hs, hs1⟩
  by_cases hsame : ∀ i, a' i = a i
  · obtain ⟨⟨i, j, hij, hi, hj⟩, -⟩ := hmaj
    exact ⟨i, j, hij, by rw [hsame]; exact hi, by rw [hsame]; exact hj⟩
  push Not at hsame
  obtain ⟨i, hi⟩ := hsame
  obtain ⟨s, hs, hTs⟩ := hsecond i
  have he : s(c₁, s) = e := by
    by_contra hne
    apply hi
    have h1' := hsec' i s hTs
    have h2' := hsec i s hTs
    rw [hagree _ _ hs hne] at h1'
    exact Option.some_inj.mp (h1'.symm.trans h2')
  have hnd : ∀ j, (T j).Nodup := fun j => (hT.1 j).1.2.1
  have hch : ∀ j, (T j).IsChain J.Adj := fun j => (hT.1 j).1.2.2
  have hother : ∀ j, j ≠ i → trackPath R' (T j) = trackPath R (T j) := by
    intro j hji
    apply trackPath_agree hagree (hch j)
    intro p hp hpe
    rw [← he] at hpe
    have hc1 : p.1 = c₁ ∨ p.2 = c₁ := by
      rcases Sym2.eq_iff.mp hpe with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨hp1, hp2⟩ := edges_head (hnd j) (hT.1 j).2.2.1 hp hc1
    have hps : p.2 = s := by
      rcases Sym2.eq_iff.mp hpe with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (hp1.symm.trans h) hs.ne
    rw [hps] at hp2
    exact hT.2.2.1 j i hji (hp2.trans hTs.symm)
  have hlast : (trackPath R' (T i)).getLast? = (trackPath R (T i)).getLast? := by
    obtain ⟨s', t, hTi⟩ := track_cons2 (hT.1 i).2.1 (hT.1 i).2.2.1
    have hs' : s' = s := by
      rw [hTi] at hTs; simpa using hTs
    subst hs'
    rw [hTi, trackPath_cons2, trackPath_cons2]
    rcases t with _ | ⟨d, t⟩
    · 
      have hlc : s' = c₂ := by
        have := (hT.1 i).2.2.2; rw [hTi] at this; simpa using this
      subst hlc
      simp only [trackPath_single, List.append_nil]
      rcases hend he with h | h
      · exact h
      · exfalso; apply hi
        have h1' := hsec' i s' hTs
        have h2' := hsec i s' hTs
        rw [h] at h1'
        exact Option.some_inj.mp (h1'.symm.trans h2')
    · have hnd' := hnd i
      rw [hTi] at hnd'
      have hch' := hch i
      rw [hTi] at hch'
      have htail : trackPath R' (s' :: d :: t) = trackPath R (s' :: d :: t) := by
        apply trackPath_agree hagree hch'.tail
        intro p hp hpe
        rw [← he] at hpe
        have hm := edges_mem hp
        have hc1 : c₁ ∈ s' :: d :: t := by
          rcases Sym2.eq_iff.mp hpe with ⟨h, -⟩ | ⟨-, h⟩
          · rw [← h]; exact hm.1
          · rw [← h]; exact hm.2
        exact (List.nodup_cons.mp hnd').1 hc1
      have hne : trackPath R (s' :: d :: t) ≠ [] :=
        trackPath_ne hR hch'.tail (by simp)
      have hne' : trackPath R' (s' :: d :: t) ≠ [] := by rw [htail]; exact hne
      rw [List.getLast?_append_of_ne_nil _ hne', List.getLast?_append_of_ne_nil _ hne, htail]
  have hupd : Function.update (fun j => trackPath R (T j)) i (trackPath R' (T i)) =
      fun j => trackPath R' (T j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (hother j hj).symm
  have hupa : Function.update a i (a' i) = a' := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      have h1' := ha' j
      rw [hother j hj, ha j] at h1'
      exact Option.some_inj.mp h1'
  obtain ⟨j, k, hjk, hj, hk⟩ := SPGT.S10.lemma_7_4 G hG (fun j => trackPath R (T j)) a b hP ha hb
    (fun j => ⟨odd_even_sub (hlen j).2, (hlen j).1⟩) i (trackPath R' (T i)) (a' i) (ha' i)
    (by rw [hlast]; exact hb i) (by rw [hupd]; exact hP') y hmaj
  rw [hupa] at hj hk
  exact ⟨j, k, hjk, hj, hk⟩
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58 S58F
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R R' : W → W → List V) (hR : IsAppearance J G R) (hR' : IsAppearance J G R')
    (b₁ b₂ : W) (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R' u v = R u v)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hodd' : Odd (R' c₁ c₂).length) (h3' : 3 ≤ (R' c₁ c₂).length)
    (hend : s(c₁, c₂) = s(b₁, b₂) →
      (R' c₁ c₂).getLast? = (R c₁ c₂).getLast? ∨ (R' c₁ c₂).head? = (R c₁ c₂).head?)
    (y : V) (hy : IsDominant J G R c₁ c₂ y) : IsDominant J G R' c₁ c₂ y := by
  refine ⟨side_transfer hG hJ hR hR' hagree hc hodd h3 hodd' h3' hend hy, ?_⟩
  have hrev : R c₂ c₁ = (R c₁ c₂).reverse := app_rev hR hc
  have hrev' : R' c₂ c₁ = (R' c₁ c₂).reverse := app_rev hR' hc
  have hl : (R c₂ c₁).length = (R c₁ c₂).length := by rw [hrev, List.length_reverse]
  have hl' : (R' c₂ c₁).length = (R' c₁ c₂).length := by rw [hrev', List.length_reverse]
  refine side_transfer hG hJ hR hR' hagree hc.symm (hl ▸ hodd) (hl ▸ h3) (hl' ▸ hodd')
    (hl' ▸ h3') ?_ ⟨hy.2, hy.1⟩
  intro he
  rw [Sym2.eq_swap] at he
  rw [hrev, hrev', List.getLast?_reverse, List.getLast?_reverse, List.head?_reverse,
    List.head?_reverse]
  exact (hend he).symm
