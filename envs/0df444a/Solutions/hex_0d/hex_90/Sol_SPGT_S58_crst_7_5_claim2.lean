-- Prove2me | solution 1 for SPGT.S58.crst_7_5_claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:23.798936+00:00
-- url     : https://prove2.me/submissions/90cb7fd2-566c-4172-9909-874fd1184e91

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
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Theorems.hex_92.hex_80.Thm_SPGT_S58_crst_7_5_claim1
import Theorems.hex_e3.hex_23.Thm_SPGT_S58_rung_replace_crst
import Theorems.hex_41.hex_64.Thm_SPGT_S58_dominance_transfer
import Theorems.hex_e0.hex_38.Thm_SPGT_S58_crst_7_5_case2_complete
import Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement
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
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem unit_of_head_last {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at h2
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? h2)
theorem cross_adj (hR : IsAppearance J G R) {p q p' q' : W} (h : J.Adj p q) (h' : J.Adj p' q')
    (hne : s(p, q) ≠ s(p', q')) {x y : V} (hx : x ∈ R p q) (hy : y ∈ R p' q') (hxy : G.Adj x y) :
    ∃ w a a', J.Adj w a ∧ J.Adj w a' ∧ a ≠ a' ∧ s(w, a) = s(p, q) ∧ s(w, a') = s(p', q') ∧
      (R w a).head? = some x ∧ (R w a').head? = some y := by
  by_cases h1 : p = p'
  · subst h1
    have hqq : q ≠ q' := by rintro rfl; exact hne rfl
    obtain ⟨hx1, hy1⟩ := (app_near hR h h' hqq hx hy).mp hxy
    exact ⟨p, q, q', h, h', hqq, rfl, rfl, hx1, hy1⟩
  by_cases h2 : p = q'
  · subst h2
    have hy' : y ∈ R p p' := (app_mem_rev hR h').mpr hy
    have hqq : q ≠ p' := by rintro rfl; exact hne (Sym2.eq_swap)
    obtain ⟨hx1, hy1⟩ := (app_near hR h h'.symm hqq hx hy').mp hxy
    exact ⟨p, q, p', h, h'.symm, hqq, rfl, Sym2.eq_swap, hx1, hy1⟩
  by_cases h3 : q = p'
  · subst h3
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hpp : p ≠ q' := h2
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h' hpp hx' hy).mp hxy
    exact ⟨q, p, q', h.symm, h', hpp, Sym2.eq_swap, rfl, hx1, hy1⟩
  by_cases h4 : q = q'
  · subst h4
    have hx' : x ∈ R q p := (app_mem_rev hR h).mpr hx
    have hy' : y ∈ R q p' := (app_mem_rev hR h').mpr hy
    obtain ⟨hx1, hy1⟩ := (app_near hR h.symm h'.symm h1 hx' hy').mp hxy
    exact ⟨q, p, p', h.symm, h'.symm, h1, Sym2.eq_swap, Sym2.eq_swap, hx1, hy1⟩
  exact absurd hxy (app_far hR h h' h1 h2 h3 h4 hx hy)
theorem appVerts_mem {v : V} (hv : v ∈ appVerts J R) : ∃ p q, J.Adj p q ∧ v ∈ R p q := hv
theorem common_end {w a a' c s s' : W} (h1 : s(w, a) = s(c, s)) (h2 : s(w, a') = s(c, s'))
    (hss : s ≠ s') (hcs : c ≠ s) (hcs' : c ≠ s') : w = c ∧ a = s ∧ a' = s' := by
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact ⟨h1, h1', h2'⟩
  · exact absurd (h1.symm.trans h2) hcs'
  · exact absurd (h2.symm.trans h1) hcs
  · exact absurd (h1.symm.trans h2) hss
theorem parity_triangle (hR : IsAppearance J G R) {c s s' : W} (h1 : J.Adj c s) (h2 : J.Adj c s')
    (h3 : J.Adj s s') (u1 : (R c s).length = 1) (u2 : (R c s').length = 1)
    (u3 : (R s s').length = 1) : False := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have c1 := hcol _ _ h1
  have c2 := hcol _ _ h2
  have c3 := hcol _ _ h3
  rw [u1, Nat.cast_one] at c1
  rw [u2, Nat.cast_one] at c2
  rw [u3, Nat.cast_one] at c3
  have h2z : (2 : ZMod 2) = 0 := rfl
  have : (1 : ZMod 2) = 0 := by
    linear_combination c1 + c2 + c3 + (2 - (col c + col s + col s')) * h2z
  exact absurd this (by decide)
theorem len_one_of {l : List V} (hnd : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l.length = 1 := by
  rw [unit_of_head_last hnd h1 h2]; rfl
theorem two_nbrs_N (hR : IsAppearance J G R) {c : W} {v z z' : V} (hv : v ∈ appVerts J R)
    (hz : z ∈ appN J R c) (hz' : z' ∈ appN J R c) (hzz : z ≠ z') (h1 : G.Adj v z)
    (h2 : G.Adj v z') : v ∈ appN J R c := by
  obtain ⟨p, q, hpq, hvpq⟩ := hv
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨s', hs', hzs'⟩ := hz'
  have hss : s ≠ s' := by rintro rfl; rw [hzs] at hzs'; exact hzz (Option.some_inj.mp hzs')
  have hzm : z ∈ R c s := List.mem_of_head? hzs
  have hzm' : z' ∈ R c s' := List.mem_of_head? hzs'
  have hne : s(c, s) ≠ s(c, s') := by
    intro he; rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hss h
    · exact hs'.ne h
  by_cases e1 : s(p, q) = s(c, s)
  · exfalso
    have hv' : v ∈ R c s := by
      rcases Sym2.eq_iff.mp e1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs hs' hne hv' hzm' h2
    obtain ⟨hw, ha, -⟩ := common_end e e' hss hs.ne hs'.ne
    rw [hw, ha, hzs] at hx1
    have : z = v := Option.some_inj.mp hx1
    rw [this] at h1; exact G.loopless.irrefl _ h1
  by_cases e2 : s(p, q) = s(c, s')
  · exfalso
    have hv' : v ∈ R c s' := by
      rcases Sym2.eq_iff.mp e2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [← hp, ← hq]; exact hvpq
      · rw [← hp, ← hq]; exact (app_mem_rev hR hpq).mpr hvpq
    obtain ⟨w, a, a', -, -, -, e, e', hx1, -⟩ := cross_adj hR hs' hs (Ne.symm hne) hv' hzm h1
    obtain ⟨hw, ha, -⟩ := common_end e e' (Ne.symm hss) hs'.ne hs.ne
    rw [hw, ha, hzs'] at hx1
    have : z' = v := Option.some_inj.mp hx1
    rw [this] at h2; exact G.loopless.irrefl _ h2
  obtain ⟨w, a, a', hwa, -, -, e, e', hx1, hy1⟩ := cross_adj hR hpq hs e1 hvpq hzm h1
  obtain ⟨w', b, b', hwb, -, -, f, f', hx2, hy2⟩ := cross_adj hR hpq hs' e2 hvpq hzm' h2
  rcases Sym2.eq_iff.mp e' with ⟨hw, -⟩ | ⟨hw, ha'⟩
  · rw [hw] at hwa hx1; exact ⟨a, hwa, hx1⟩
  rcases Sym2.eq_iff.mp f' with ⟨hw', -⟩ | ⟨hw', hb'⟩
  · rw [hw'] at hwb hx2; exact ⟨b, hwb, hx2⟩
  exfalso
  rw [hw, ha'] at hy1
  rw [hw', hb'] at hy2
  have u1 : (R c s).length = 1 := len_one_of (app_ip hR hs).2.1 hzs (by rw [← app_head_rev hR hs]; exact hy1)
  have u2 : (R c s').length = 1 := len_one_of (app_ip hR hs').2.1 hzs' (by rw [← app_head_rev hR hs']; exact hy2)
  have hpq1 : s(s, a) = s(s', b) := by rw [← hw, ← hw']; exact e.trans f.symm
  rcases Sym2.eq_iff.mp hpq1 with ⟨h, -⟩ | ⟨hb, ha⟩
  · exact hss h
  rw [hw, ha] at hwa hx1
  rw [hw', ← hb] at hx2
  have u3 : (R s s').length = 1 := len_one_of (app_ip hR hwa).2.1 hx1 (by rw [← app_head_rev hR hwa]; exact hx2)
  exact parity_triangle hR hs hs' hwa u1 u2 u3
end
end S58F
open StrongPerfectGraph.Main
namespace S58F
variable {V : Type*}
section comp
variable {G : SimpleGraph V}
theorem c_reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem c_reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem c_reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (c_reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  c_reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, c_reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section conn
variable {G : SimpleGraph V}
theorem rset_eq {X : Set V} {x y : V} (hy : y ∈ RSet G X x) : RSet G X y = RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  ext z; constructor
  · rintro ⟨_, hz, hr'⟩; exact ⟨hx, hz, hr.trans hr'⟩
  · rintro ⟨_, hz, hr'⟩; exact ⟨hyX, hz, hr.symm.trans hr'⟩
theorem rset_adj {X : Set V} {x y z : V} (hy : y ∈ RSet G X x) (hz : z ∈ X) (h : G.Adj y z) :
    z ∈ RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  exact ⟨hx, hz, hr.trans (c_reach_of_adj hyX hz h)⟩
theorem conn_hub {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, ∃ T ⊆ X, x ∈ T ∧ z ∈ T ∧ IsConnectedSet G T) : IsConnectedSet G X := by
  have key : ∀ x (hx : x ∈ X), (G.induce X).Reachable ⟨z, hz⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨T, hTX, hxT, hzT, hT⟩ := h x hx
    exact c_reach_mono hTX hzT hxT (hT z hzT x hxT)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_union {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T) {x : V}
    (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  apply conn_hub (z := x) (Or.inl hxS)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨S, Set.subset_union_left, hy, hxS, hS⟩
  · exact ⟨T, Set.subset_union_right, hy, hxT, hT⟩
theorem conn_insert {Y : Set V} (hY : IsConnectedSet G Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : G.Adj v y0) : IsConnectedSet G (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : G.induce Y →g G.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (G.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (G.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem conn_union_adj {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hxy : G.Adj x y) : IsConnectedSet G (S ∪ T) := by
  have h1 : IsConnectedSet G (insert y S) := conn_insert hS hx hxy.symm
  have he : S ∪ T = insert y S ∪ T := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h
  rw [he]; exact conn_union h1 hT (Set.mem_insert _ _) hy
theorem conn_single (x : V) : IsConnectedSet G {x} := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; rfl
theorem conn_of_chain : ∀ (l : List V),
    (∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h)) →
    IsConnectedSet G {v | v ∈ l}
  | [], _ => by intro u hu; simp at hu
  | [x], _ => by
    intro u hu v hv
    simp only [List.mem_singleton, Set.mem_ofPred_eq] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: l, h => by
    have ih := conn_of_chain (y :: l) (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)
    have hxy : G.Adj x y := by simpa using h 0 (by simp)
    have := conn_insert ih (y0 := y) (by simp) hxy
    convert this using 1
    ext v; simp
theorem chain_of_ip {l : List V} (hl : IsInducedPath G l) :
    ∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h) := by
  intro i h
  have := (hl.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem comp_eq_of_conn {X C : Set V} (hX : IsConnectedSet G X) (hC : IsComponentOf G X C) :
    C = X :=
  Set.Subset.antisymm hC.2.1 (hC.2.2.2 X hC.2.1 le_rfl hX)
theorem comp_meets {X P Q : Set V}
    (h : ∀ c ∈ X, ∃ T ⊆ X, c ∈ T ∧ IsConnectedSet G T ∧ (T ∩ P).Nonempty ∧ (T ∩ Q).Nonempty)
    (C : Set V) (hC : IsComponentOf G X C) : (C ∩ P).Nonempty ∧ (C ∩ Q).Nonempty := by
  obtain ⟨c, hc⟩ := hC.1
  obtain ⟨T, hTX, hcT, hT, ⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩ := h c (hC.2.1 hc)
  have hu : IsConnectedSet G (C ∪ T) := conn_union hC.2.2.1 hT hc hcT
  have hsub := hC.2.2.2 (C ∪ T) Set.subset_union_left (Set.union_subset hC.2.1 hTX) hu
  exact ⟨⟨p, hsub (Or.inr hpT), hp⟩, ⟨q, hsub (Or.inr hqT), hq⟩⟩
end conn
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem same_rung (hR : IsAppearance J G R) {u v p q : W} (huv : J.Adj u v) (hpq : J.Adj p q)
    {x : V} (hx : x ∈ R u v) (hx' : x ∈ R p q) : s(u, v) = s(p, q) := by
  by_contra h; exact app_disj hR huv hpq h hx hx'
theorem memN_rung (hR : IsAppearance J G R) {c u v : W} (huv : J.Adj u v) {x : V}
    (hx : x ∈ R u v) (hN : x ∈ appN J R c) :
    (c = u ∧ (R u v).head? = some x) ∨ (c = v ∧ (R u v).getLast? = some x) := by
  obtain ⟨w, hcw, hh⟩ := hN
  have hxm : x ∈ R c w := List.mem_of_head? hh
  rcases Sym2.eq_iff.mp (same_rung hR hcw huv hxm hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact Or.inl ⟨rfl, hh⟩
  · subst h1; subst h2; right; refine ⟨rfl, ?_⟩
    rw [← app_head_rev hR huv]; exact hh
theorem exists_head (hR : IsAppearance J G R) {c x : W} (h : J.Adj c x) :
    ∃ v, (R c x).head? = some v := by
  rcases hrc : R c x with _ | ⟨v, t⟩
  · exact absurd hrc (app_ne hR h)
  · exact ⟨v, rfl⟩
theorem heads_ne (hR : IsAppearance J G R) {c x x' : W} (h : J.Adj c x) (h' : J.Adj c x')
    (hxx : x ≠ x') {v v' : V} (hv : (R c x).head? = some v) (hv' : (R c x').head? = some v') :
    v ≠ v' := by
  rintro rfl
  have hne : s(c, x) ≠ s(c, x') := by
    intro he; rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hxx h2
    · exact h.ne h2.symm
  exact app_disj hR h h' hne (List.mem_of_head? hv) (List.mem_of_head? hv')
theorem three_heads [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {c d : W} (hcd : J.Adj c d) :
    ∃ x₁ x₂ x₃ : V, x₁ ∈ appN J R c ∧ x₂ ∈ appN J R c ∧ x₃ ∈ appN J R c ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  obtain ⟨e, he, he1, -⟩ := three_nbrs hJ c d d hcd.ne.symm hcd.ne.symm
  obtain ⟨f, hf, hf1, hf2⟩ := three_nbrs hJ c d e hcd.ne.symm he.ne.symm
  obtain ⟨v₁, h₁⟩ := exists_head hR hcd
  obtain ⟨v₂, h₂⟩ := exists_head hR he
  obtain ⟨v₃, h₃⟩ := exists_head hR hf
  exact ⟨v₁, v₂, v₃, ⟨d, hcd, h₁⟩, ⟨e, he, h₂⟩, ⟨f, hf, h₃⟩,
    heads_ne hR hcd he (Ne.symm he1) h₁ h₂, heads_ne hR hcd hf (Ne.symm hf1) h₁ h₃,
    heads_ne hR he hf (Ne.symm hf2) h₂ h₃⟩
theorem two_adj_N [Fintype W] [DecidableEq W] [Finite V] (hJ : IsThreeConn J)
    (hR : IsAppearance J G R) {c d : W} (hcd : J.Adj c d) {y : V}
    (hy : {x | x ∈ appN J R c ∧ ¬ G.Adj y x}.ncard ≤ 1) :
    ∃ z z', z ∈ appN J R c ∧ z' ∈ appN J R c ∧ z ≠ z' ∧ G.Adj y z ∧ G.Adj y z' := by
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩ := three_heads hJ hR hcd
  have key : ∀ x, x ∈ appN J R c → x ∉ {x | x ∈ appN J R c ∧ ¬ G.Adj y x} → G.Adj y x := by
    intro x hx hn; by_contra h; exact hn ⟨hx, h⟩
  rcases two_of_three hy h12 h13 h23 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨x₁, x₂, h1, h2, h12, key _ h1 a, key _ h2 b⟩
  · exact ⟨x₁, x₃, h1, h3, h13, key _ h1 a, key _ h3 b⟩
  · exact ⟨x₂, x₃, h2, h3, h23, key _ h2 a, key _ h3 b⟩
theorem dom_not_mem [Fintype W] [DecidableEq W] [Finite V] (hJ : IsThreeConn J)
    (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂) (h3 : 3 ≤ (R c₁ c₂).length)
    {y : V} (hy : IsDominant J G R c₁ c₂ y) : y ∉ appVerts J R := by
  intro hyL
  obtain ⟨z, z', hz, hz', hzz, h1, h2⟩ := two_adj_N hJ hR hc hy.1
  have hy1 := two_nbrs_N hR hyL hz hz' hzz h1 h2
  obtain ⟨w, w', hw, hw', hww, h1', h2'⟩ := two_adj_N hJ hR hc.symm hy.2
  have hy2 := two_nbrs_N hR hyL hw hw' hww h1' h2'
  obtain ⟨a, ha, hha⟩ := hy1
  have hm : y ∈ R c₁ a := List.mem_of_head? hha
  rcases memN_rung hR ha hm hy2 with ⟨h, -⟩ | ⟨h, hl⟩
  · exact hc.ne h.symm
  · subst h
    exact head_ne_last (app_ip hR hc).2.1 (by omega) hha hl
theorem major_dom [Finite V] {c₁ c₂ : W} {f : V} (hR : IsAppearance J G R)
    (hm : IsMajor J G (appS R) (appN J R) f) : IsDominant J G R c₁ c₂ f := by
  have side : ∀ c, {x | x ∈ appN J R c ∧ ¬ G.Adj f x}.ncard ≤ 1 := by
    intro c
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro x x' hx hx'
    obtain ⟨⟨v, hv, hhv⟩, hnx⟩ := hx
    obtain ⟨v', hv', hhv'⟩ := hx'.1
    have hvv := hm.2 c v v' hv hv'
      (fun hsub => hnx (hsub ⟨⟨v, hv, hhv⟩, List.mem_of_head? hhv⟩))
      (fun hsub => hx'.2 (hsub ⟨⟨v', hv', hhv'⟩, List.mem_of_head? hhv'⟩))
    subst hvv
    rw [hhv] at hhv'; exact Option.some_inj.mp hhv'
  exact ⟨side c₁, side c₂⟩
theorem sideS_mem {c₁ c₂ : W} {Y : Set V} {v : V} :
    v ∈ sideS J G R c₁ c₂ Y ↔ v ∈ R c₁ c₂ ∧ v ∉ sepSet J G R c₁ c₂ Y := Iff.rfl
theorem not_sep_of {c₁ c₂ : W} {Y : Set V} {v : V} (hvY : v ∉ Y) (hv : ¬ IsCompleteTo G v Y) :
    v ∉ sepSet J G R c₁ c₂ Y := by
  rintro (h | ⟨h, -⟩)
  · exact hvY h
  · exact hv h
theorem sep_of_N {c₁ c₂ : W} {Y : Set V} {v : V} (hv : IsCompleteTo G v Y)
    (hN : v ∈ appN J R c₁ ∨ v ∈ appN J R c₂) : v ∈ sepSet J G R c₁ c₂ Y :=
  Or.inr ⟨hv, Or.inr hN⟩
theorem no_ST [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length) {Y : Set V}
    (hY : IsConnectedSet Gᶜ Y) (hdom : ∀ y ∈ Y, IsDominant J G R c₁ c₂ y) {s t : V}
    (hs : s ∈ sideS J G R c₁ c₂ Y) (ht : t ∈ sideT J G R c₁ c₂ Y) : ¬ G.Adj s t := by
  intro hst
  obtain ⟨hcl1, hcl2⟩ := crst_7_5_claim1 G hG J hJ R hR c₁ c₂ hc hodd h3 Y hY hdom
  obtain ⟨⟨p, q, hpq, htpq⟩, htR, htsep⟩ := ht
  have hne : s(c₁, c₂) ≠ s(p, q) := by
    intro he
    apply htR
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact htpq
    · rw [h1, h2]; exact (app_mem_rev hR hpq).mpr htpq
  obtain ⟨w, a, a', hwa, hwa', -, e, e', hx1, hy1⟩ := cross_adj hR hc hpq hne hs.1 htpq hst
  have hsN : s ∈ appN J R w := ⟨a, hwa, hx1⟩
  have htN : t ∈ appN J R w := ⟨a', hwa', hy1⟩
  have hsY : ¬ IsCompleteTo G s Y := fun h => hs.2 (Or.inr ⟨h, Or.inr (by
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (h1 ▸ hsN)
    · exact Or.inr (h1 ▸ hsN))⟩)
  have htY : ¬ IsCompleteTo G t Y := fun h => htsep (Or.inr ⟨h, Or.inr (by
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (h1 ▸ htN)
    · exact Or.inr (h1 ▸ htN))⟩)
  have hst' : s ≠ t := by rintro rfl; exact htR hs.1
  rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl1
    exact hst' (hcl1 ⟨h1 ▸ hsN, hsY⟩ ⟨h1 ▸ htN, htY⟩)
  · rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl2
    exact hst' (hcl2 ⟨h1 ▸ hsN, hsY⟩ ⟨h1 ▸ htN, htY⟩)
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable {G : SimpleGraph V}
theorem seg [Finite V] {F Z : Set V} (hF : IsConnectedSet G F) (hZF : Z ⊆ F) (hZ : Z.Nonempty)
    {f₀ : V} (hf₀ : f₀ ∈ F) (hf₀Z : f₀ ∉ Z) :
    ∃ K ⊆ F, (∀ k ∈ K, k ∉ Z) ∧ f₀ ∈ K ∧ IsConnectedSet G K ∧ K.ncard < F.ncard ∧
      ∃ k ∈ K, ∃ z ∈ Z, G.Adj k z := by
  set X : Set V := {v | v ∈ F ∧ v ∉ Z} with hX
  have hf₀X : f₀ ∈ X := ⟨hf₀, hf₀Z⟩
  set K := RSet G X f₀ with hK
  have hKX : K ⊆ X := rset_sub
  have hKF : K ⊆ F := fun k hk => (hKX hk).1
  obtain ⟨z₀, hz₀⟩ := hZ
  refine ⟨K, hKF, fun k hk => (hKX hk).2, self_mem_rset hf₀X, rset_conn hf₀X, ?_, ?_⟩
  · apply Set.ncard_lt_ncard _ (Set.toFinite F)
    refine ⟨hKF, fun h => ?_⟩
    exact (hKX (h (hZF hz₀))).2 hz₀
  · by_contra hno
    push Not at hno
    apply not_conn_split (S := F) (P := K) (Q := {v | v ∈ F ∧ v ∉ K}) (G := G) _ _
      ⟨f₀, self_mem_rset hf₀X⟩ ⟨z₀, hZF hz₀, fun h => (hKX h).2 hz₀⟩ _ hF
    · ext v; constructor
      · intro hv; by_cases hvK : v ∈ K
        · exact Or.inl hvK
        · exact Or.inr ⟨hv, hvK⟩
      · rintro (h | h)
        · exact hKF h
        · exact h.1
    · rw [Set.disjoint_left]; intro v hv h; exact h.2 hv
    · intro p hp q hq hpq
      by_cases hqZ : q ∈ Z
      · exact hno p hp q hqZ hpq
      · exact hq.2 (rset_adj hp ⟨hq.1, hqZ⟩ hpq)
end
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem len_sym (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).length = (R u v).length := by
  rw [app_rev hR h, List.length_reverse]
theorem diag_even (hR : IsAppearance J G R) {x y z : W} (hxy : J.Adj x y) (hyz : J.Adj y z)
    (hxz : J.Adj x z) (h1 : (R x y).length = 1) (h2 : (R y z).length = 1) :
    Even (R x z).length := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have c1 := hcol _ _ hxy
  have c2 := hcol _ _ hyz
  have c3 := hcol _ _ hxz
  rw [h1, Nat.cast_one] at c1
  rw [h2, Nat.cast_one] at c2
  have h2z : (2 : ZMod 2) = 0 := rfl
  have : ((R x z).length : ZMod 2) = 0 := by
    rw [← c3]; linear_combination c1 + c2 + (1 - col y) * h2z
  rw [ZMod.natCast_eq_zero_iff_even] at this
  exact this
theorem nondeg [Fintype W] [DecidableEq W] (hR : IsAppearance J G R) {c₁ c₂ : W}
    (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length) :
    IsK4Graph J → ¬ IsDegenerateApp J R := by
  intro hK hD
  rcases hD with ⟨-, a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3', h4⟩ | ⟨hn, -⟩
  · obtain ⟨e⟩ := hK
    have hadj : ∀ u v, u ≠ v → J.Adj u v := by
      intro u v h
      rw [← e.map_adj_iff]
      simpa using e.injective.ne h
    have hcard : Fintype.card W = 4 := by rw [Fintype.card_congr e.toEquiv]; simp
    have huniv : ({a, b, c, d} : Finset W) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard]
      simp [hab, hac, had, hbc, hbd, hcd]
    have hmem : ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d := by
      intro w
      have : w ∈ ({a, b, c, d} : Finset W) := by rw [huniv]; exact Finset.mem_univ w
      simpa using this
    have h1' : (R b a).length = 1 := by rw [len_sym hR (hadj _ _ hab)]; exact h1
    have h2' : (R c b).length = 1 := by rw [len_sym hR (hadj _ _ hbc)]; exact h2
    have h3'' : (R d c).length = 1 := by rw [len_sym hR (hadj _ _ hcd)]; exact h3'
    have h4' : (R a d).length = 1 := by
      rw [len_sym hR (hadj _ _ (Ne.symm had))]; exact h4
    have hne := Nat.not_even_iff_odd.mpr hodd
    rcases hmem c₁ with e1 | e1 | e1 | e1 <;> rcases hmem c₂ with e2 | e2 | e2 | e2 <;>
      rw [e1, e2] at hc hne h3 <;>
      first
      | exact hc.ne rfl
      | omega
      | exact hne (diag_even hR (hadj a b hab) (hadj b c hbc) hc h1 h2)
      | exact hne (diag_even hR (hadj c b (Ne.symm hbc)) (hadj b a (Ne.symm hab)) hc h2' h1')
      | exact hne (diag_even hR (hadj b c hbc) (hadj c d hcd) hc h2 h3')
      | exact hne (diag_even hR (hadj d c (Ne.symm hcd)) (hadj c b (Ne.symm hbc)) hc h3'' h2')
  · exact hn hK
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
def C2Hyp (G : SimpleGraph V) (J : SimpleGraph W) (Y : Set V) (c₁ c₂ : W)
    (R : W → W → List V) (F : Set V) : Prop :=
  IsAppearance J G R ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length ∧
    IsMaxDomSet J G R c₁ c₂ Y ∧ IsConnectedSet G F ∧ (∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ Y) ∧
    (∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ Y, G.Adj f s) ∧
    (∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ Y, G.Adj f t)
section
variable {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem dom_swap {c₁ c₂ : W} {y : V} :
    IsDominant J G R c₁ c₂ y ↔ IsDominant J G R c₂ c₁ y := ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
theorem sep_swap {c₁ c₂ : W} {Y : Set V} :
    sepSet J G R c₁ c₂ Y = sepSet J G R c₂ c₁ Y := by
  ext v; simp only [sepSet, Set.mem_union, Set.mem_setOf_eq]; tauto
theorem maxdom_swap {c₁ c₂ : W} {Y : Set V} :
    IsMaxDomSet J G R c₁ c₂ Y ↔ IsMaxDomSet J G R c₂ c₁ Y := by
  unfold IsMaxDomSet
  simp only [dom_swap (c₁ := c₁) (c₂ := c₂)]
theorem mem_rung_swap (hR : IsAppearance J G R) {c₁ c₂ : W} (hc : J.Adj c₁ c₂) {v : V} :
    v ∈ R c₂ c₁ ↔ v ∈ R c₁ c₂ := app_mem_rev hR hc
theorem hyp_swap {Y : Set V} {c₁ c₂ : W} (hc : J.Adj c₁ c₂) {F : Set V}
    (h : C2Hyp G J Y c₁ c₂ R F) : C2Hyp G J Y c₂ c₁ R F := by
  obtain ⟨hR, hodd, h3, hY, hF, hFsep, ⟨f, hf, s, hs, hfs⟩, ⟨f', hf', t, ht, hft⟩⟩ := h
  have hl : (R c₂ c₁).length = (R c₁ c₂).length := len_sym hR hc
  refine ⟨hR, hl ▸ hodd, hl ▸ h3, maxdom_swap.mp hY, hF, ?_, ⟨f, hf, s, ?_, hfs⟩,
    ⟨f', hf', t, ?_, hft⟩⟩
  · intro x hx; rw [← sep_swap]; exact hFsep x hx
  · exact ⟨(mem_rung_swap hR hc).mpr hs.1, by rw [← sep_swap]; exact hs.2⟩
  · exact ⟨ht.1, fun h => ht.2.1 ((mem_rung_swap hR hc).mp h), by rw [← sep_swap]; exact ht.2.2⟩
theorem dom_of_sub [Finite V] {c₁ c₂ : W} {f a b : V}
    (h1 : ∀ x ∈ appN J R c₁, ¬ G.Adj f x → x = a) (h2 : ∀ x ∈ appN J R c₂, ¬ G.Adj f x → x = b) :
    IsDominant J G R c₁ c₂ f := by
  constructor
  · rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro x x' hx hx'
    rw [h1 x hx.1 hx.2, h1 x' hx'.1 hx'.2]
  · rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro x x' hx hx'
    rw [h2 x hx.1 hx.2, h2 x' hx'.1 hx'.2]
theorem not_dom_outside [Finite V] {c₁ c₂ : W} {Y : Set V} (hY : IsMaxDomSet J G R c₁ c₂ Y)
    (hYne : Y.Nonempty) {f : V} (hfY : f ∉ Y) (hfX : ¬ IsCompleteTo G f Y) :
    ¬ IsDominant J G R c₁ c₂ f := by
  intro hd
  obtain ⟨y₀, hy₀, hny⟩ : ∃ y₀ ∈ Y, ¬ G.Adj f y₀ := by
    by_contra h; push Not at h; exact hfX h
  have hne : f ≠ y₀ := fun h => hfY (h ▸ hy₀)
  have hconn : IsConnectedSet Gᶜ (insert f Y) :=
    conn_insert hY.1 hy₀ ((SimpleGraph.compl_adj G f y₀).mpr ⟨hne, hny⟩)
  have hsub := hY.2.2 (insert f Y) (Set.subset_insert f Y) hconn (by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hd
    · exact hY.2.1 z hz)
  exact hfY (hsub (Set.mem_insert f Y))
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {Y : Set V}
theorem finishST (hG : IsBerge G) (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    {R' : W → W → List V} (hR' : IsAppearance J G R') (hodd' : Odd (R' c₁ c₂).length)
    (h3' : 3 ≤ (R' c₁ c₂).length) (hmax' : IsMaxDomSet J G R' c₁ c₂ Y) {F : Set V}
    (hF : IsConnectedSet G F) (hFs : ∀ f ∈ F, f ∉ Y ∧ ¬ IsCompleteTo G f Y) {Z : Set V}
    (hZF : Z ⊆ F) (hZne : Z.Nonempty) (hZT : Z ⊆ sideT J G R' c₁ c₂ Y) {f₀ a : V}
    (hf₀ : f₀ ∈ F) (ha : a ∈ sideS J G R' c₁ c₂ Y) (hfa : G.Adj f₀ a)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  have hf₀Z : f₀ ∉ Z := fun h =>
    no_ST hG hJ hR' hc hodd' h3' hmax'.1 hmax'.2.1 ha (hZT h) hfa.symm
  obtain ⟨K, hKF, -, hf₀K, hKc, hKcard, k, hk, z, hz, hkz⟩ := seg hF hZF hZne hf₀ hf₀Z
  exact IH R' K hKcard ⟨hR', hodd', h3', hmax', hKc,
    fun x hx => not_sep_of (hFs x (hKF hx)).1 (hFs x (hKF hx)).2, ⟨f₀, hf₀K, a, ha, hfa⟩,
    ⟨k, hk, z, hZT hz, hkz⟩⟩
theorem finishTS (hG : IsBerge G) (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    {R' : W → W → List V} (hR' : IsAppearance J G R') (hodd' : Odd (R' c₁ c₂).length)
    (h3' : 3 ≤ (R' c₁ c₂).length) (hmax' : IsMaxDomSet J G R' c₁ c₂ Y) {F : Set V}
    (hF : IsConnectedSet G F) (hFs : ∀ f ∈ F, f ∉ Y ∧ ¬ IsCompleteTo G f Y) {Z : Set V}
    (hZF : Z ⊆ F) (hZne : Z.Nonempty) (hZS : Z ⊆ sideS J G R' c₁ c₂ Y) {f₀ a : V}
    (hf₀ : f₀ ∈ F) (ha : a ∈ sideT J G R' c₁ c₂ Y) (hfa : G.Adj f₀ a)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  have hf₀Z : f₀ ∉ Z := fun h =>
    no_ST hG hJ hR' hc hodd' h3' hmax'.1 hmax'.2.1 (hZS h) ha hfa
  obtain ⟨K, hKF, -, hf₀K, hKc, hKcard, k, hk, z, hz, hkz⟩ := seg hF hZF hZne hf₀ hf₀Z
  exact IH R' K hKcard ⟨hR', hodd', h3', hmax', hKc,
    fun x hx => not_sep_of (hFs x (hKF hx)).1 (hFs x (hKF hx)).2, ⟨k, hk, z, hZS hz, hkz⟩,
    ⟨f₀, hf₀K, a, ha, hfa⟩⟩
theorem reduce_goal (hG : IsBerge G) (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    {R : W → W → List V} {F : Set V} (h : C2Hyp G J Y c₁ c₂ R F)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G)
    (hFL : ¬ ∀ f ∈ F, f ∉ appVerts J R) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  obtain ⟨hR, hodd, h3, hYm, hF, hFsep, ⟨fs, hfs, s, hs, hfss⟩, ⟨ft, hft, t, ht, hftt⟩⟩ := h
  have hST := fun {a b : V} (ha : a ∈ sideS J G R c₁ c₂ Y) (hb : b ∈ sideT J G R c₁ c₂ Y) =>
    no_ST hG hJ hR hc hodd h3 hYm.1 hYm.2.1 ha hb
  by_cases hT : ∃ x ∈ F, x ∈ sideT J G R c₁ c₂ Y
  · obtain ⟨x, hxF, hxT⟩ := hT
    set Z : Set V := {v | v ∈ F ∧ v ∈ sideT J G R c₁ c₂ Y}
    have hfsZ : fs ∉ Z := fun h => hST hs h.2 hfss.symm
    obtain ⟨K, hKF, -, hfsK, hKc, hKcard, k, hk, z, hz, hkz⟩ :=
      seg (Z := Z) hF (fun v hv => hv.1) ⟨x, hxF, hxT⟩ hfs hfsZ
    exact IH R K hKcard ⟨hR, hodd, h3, hYm, hKc, fun v hv => hFsep v (hKF hv),
      ⟨fs, hfsK, s, hs, hfss⟩, ⟨k, hk, z, hz.2, hkz⟩⟩
  by_cases hS : ∃ x ∈ F, x ∈ sideS J G R c₁ c₂ Y
  · obtain ⟨x, hxF, hxS⟩ := hS
    set Z : Set V := {v | v ∈ F ∧ v ∈ sideS J G R c₁ c₂ Y}
    have hftZ : ft ∉ Z := fun h => hST h.2 ht hftt
    obtain ⟨K, hKF, -, hftK, hKc, hKcard, k, hk, z, hz, hkz⟩ :=
      seg (Z := Z) hF (fun v hv => hv.1) ⟨x, hxF, hxS⟩ hft hftZ
    exact IH R K hKcard ⟨hR, hodd, h3, hYm, hKc, fun v hv => hFsep v (hKF hv),
      ⟨k, hk, z, hz.2, hkz⟩, ⟨ft, hftK, t, ht, hftt⟩⟩
  exfalso
  apply hFL
  intro f hf hfL
  by_cases hfR : f ∈ R c₁ c₂
  · exact hS ⟨f, hf, hfR, hFsep f hf⟩
  · exact hT ⟨f, hf, hfL, hfR, hFsep f hf⟩
theorem N_of_rung {R : W → W → List V} (hR : IsAppearance J G R) {p q c : W} (hpq : J.Adj p q)
    {t : V} (h : (c = p ∧ (R p q).head? = some t) ∨ (c = q ∧ (R p q).getLast? = some t)) :
    t ∈ appN J R c := by
  rcases h with ⟨rfl, hh⟩ | ⟨rfl, hl⟩
  · exact ⟨q, hpq, hh⟩
  · exact ⟨p, hpq.symm, by rw [app_head_rev hR hpq]; exact hl⟩
theorem T_transfer {R R' : W → W → List V} (hR : IsAppearance J G R)
    (hR' : IsAppearance J G R') {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    (hag : ∀ u v, J.Adj u v → s(u, v) ≠ s(c₁, c₂) → R' u v = R u v)
    (hsub : ∀ z ∈ R' c₁ c₂, z ∉ appVerts J R ∨ z ∈ R c₁ c₂) {t : V}
    (ht : t ∈ sideT J G R c₁ c₂ Y) : t ∈ sideT J G R' c₁ c₂ Y := by
  obtain ⟨⟨p, q, hpq, htpq⟩, htR, htsep⟩ := ht
  have hne : s(p, q) ≠ s(c₁, c₂) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact htR htpq
    · subst h1; subst h2; exact htR ((app_mem_rev hR hpq).mpr htpq)
  have htpq' : t ∈ R' p q := by rw [hag p q hpq hne]; exact htpq
  refine ⟨⟨p, q, hpq, htpq'⟩, ?_, ?_⟩
  · intro h
    rcases hsub t h with h' | h'
    · exact h' ⟨p, q, hpq, htpq⟩
    · exact htR h'
  · rintro (hY | ⟨hcY, hL⟩)
    · exact htsep (Or.inl hY)
    · apply htsep (Or.inr ⟨hcY, Or.inr ?_⟩)
      rcases hL with hn | hN | hN
      · exact absurd ⟨p, q, hpq, htpq'⟩ hn
      · have := memN_rung hR' hpq htpq' hN
        rw [hag p q hpq hne] at this
        exact Or.inl (N_of_rung hR hpq this)
      · have := memN_rung hR' hpq htpq' hN
        rw [hag p q hpq hne] at this
        exact Or.inr (N_of_rung hR hpq this)
theorem two_le_of_ne {l : List V} {a b : V} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hab : a ≠ b) : 2 ≤ l.length := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem three_of_odd {n : ℕ} (h2 : 2 ≤ n) (h : Odd n) : 3 ≤ n := by
  obtain ⟨k, hk⟩ := h; omega
theorem odd_of_mod {n m : ℕ} (h : n % 2 = m % 2) (hm : Odd m) : Odd n := by
  rw [Nat.odd_iff] at hm ⊢; omega
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {Y : Set V}
theorem stepA (hG : IsBerge G) (hJ : IsThreeConn J) {c₁ c₂ : W} (hc : J.Adj c₁ c₂)
    {R : W → W → List V} {F : Set V} (h : C2Hyp G J Y c₁ c₂ R F)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G)
    (hFL : ∀ f ∈ F, f ∉ appVerts J R)
    (P : List V) (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (b₁ b₂ : W) (r₁ r₂ : V) (hb : J.Adj b₁ b₂) (hr₁ : (R b₁ b₂).head? = some r₁)
    (hr₂ : (R b₁ b₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1)))
    (hbe : s(b₁, b₂) ≠ s(c₁, c₂)) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  obtain ⟨hR, hodd, h3, hYm, hF, hFsep, ⟨fs, hfs, s, hs, hfss⟩, -⟩ := h
  have hFs : ∀ f ∈ F, f ∉ Y ∧ ¬ IsCompleteTo G f Y := fun f hf =>
    ⟨fun hy => hFsep f hf (Or.inl hy), fun hc' => hFsep f hf (Or.inr ⟨hc', Or.inl (hFL f hf)⟩)⟩
  have hPd : ∀ z ∈ P, z ∉ appVerts J R := fun z hz => hFL z (hPF z hz)
  obtain ⟨R', hR', hag, -, hPin, -, -, -, -⟩ :=
    rung_replace_crst G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ b₁ b₂ r₁ r₂ hb hr₁ hr₂ hcase
  have hbe' : s(c₁, c₂) ≠ s(b₁, b₂) := Ne.symm hbe
  have hc' : R' c₁ c₂ = R c₁ c₂ := hag c₁ c₂ hc hbe'
  have hodd' : Odd (R' c₁ c₂).length := by rw [hc']; exact hodd
  have h3' : 3 ≤ (R' c₁ c₂).length := by rw [hc']; exact h3
  have hag' : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R u v = R' u v :=
    fun u v h hne => (hag u v h hne).symm
  have hmax' : IsMaxDomSet J G R' c₁ c₂ Y :=
    ⟨hYm.1, fun y hy => dominance_transfer G hG J hJ R R' hR hR' b₁ b₂ hag c₁ c₂ hc hodd h3
        hodd' h3' (fun he => absurd he hbe') y (hYm.2.1 y hy),
      fun Y' hYY' hY'c hY'd => hYm.2.2 Y' hYY' hY'c (fun y hy =>
        dominance_transfer G hG J hJ R' R hR' hR b₁ b₂ hag' c₁ c₂ hc hodd' h3' hodd h3
          (fun he => absurd he hbe') y (hY'd y hy))⟩
  have hsR' : s ∈ R' c₁ c₂ := by rw [hc']; exact hs.1
  have hsS' : s ∈ sideS J G R' c₁ c₂ Y := by
    refine ⟨hsR', ?_⟩
    rintro (hsY | ⟨hsc, hsL⟩)
    · exact hs.2 (Or.inl hsY)
    · apply hs.2; right; refine ⟨hsc, Or.inr ?_⟩
      rcases hsL with hn | hN | hN
      · exact absurd ⟨c₁, c₂, hc, hsR'⟩ hn
      · have := memN_rung hR' hc hsR' hN
        rw [hc'] at this
        exact Or.inl (N_of_rung hR hc this)
      · have := memN_rung hR' hc hsR' hN
        rw [hc'] at this
        exact Or.inr (N_of_rung hR hc this)
  have hZT : {x | x ∈ P} ⊆ sideT J G R' c₁ c₂ Y := by
    intro x hx
    refine ⟨⟨b₁, b₂, hb, hPin x hx⟩, ?_, not_sep_of (hFs x (hPF x hx)).1 (hFs x (hPF x hx)).2⟩
    rw [hc']; intro hxR; exact hPd x hx ⟨c₁, c₂, hc, hxR⟩
  have hp₁ : p₁ ∈ P := List.mem_of_head? h₁
  exact finishST hG hJ hc hR' hodd' h3' hmax' hF hFs (fun x hx => hPF x hx) ⟨p₁, hp₁⟩ hZT hfs
    hsS' hfss IH
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {Y : Set V}
theorem not_mem_take_of_last {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i + 1 < l.length)
    {x : V} (hx : l.getLast? = some x) : x ∉ l.take (i + 1) := by
  intro hm
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at hjx
  rw [List.length_take] at hj
  have hjl : j < l.length := by omega
  have h1 : l.getLast? = some l[j] := by rw [hjx]; exact hx
  rw [last_iff hnd hjl] at h1
  omega
theorem mem_take_of_get {l : List V} {i : ℕ} (hi : i < l.length) : l[i] ∈ l.take (i + 1) := by
  have : (l.take (i + 1))[i]'(by rw [List.length_take]; omega) = l[i] := by
    rw [List.getElem_take]
  rw [← this]; exact List.getElem_mem _
theorem stepB (hG : IsBerge G) (hJ : IsThreeConn J) (hYne : Y.Nonempty) {c₁ c₂ : W}
    (hc : J.Adj c₁ c₂) {R : W → W → List V} {F : Set V} (h : C2Hyp G J Y c₁ c₂ R F)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G)
    (hFL : ∀ f ∈ F, f ∉ appVerts J R)
    (P : List V) (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (r₁ r₂ : V) (hr₁ : (R c₁ c₂).head? = some r₁)
    (hr₂ : (R c₁ c₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R c₁ c₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ R c₁ c₂)) ∨
           ((∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R c₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ appN J R c₂)) ∧
              P.length % 2 = (R c₁ c₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R c₁ ∨ x ∈ appN J R c₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R c₁ ∨ x ∈ appN J R c₂ ∨ x ∈ R c₁ c₂) ∧
              Even ((R c₁ c₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R c₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ appN J R c₂)) ∧
              Even (P.length - 1))) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  have h0 := h
  obtain ⟨hR, hodd, h3, hYm, hF, hFsep, ⟨fs, hfs, s, hs, hfss⟩, ⟨ft, hft, t, ht, hftt⟩⟩ := h
  have hFs : ∀ f ∈ F, f ∉ Y ∧ ¬ IsCompleteTo G f Y := fun f hf =>
    ⟨fun hy => hFsep f hf (Or.inl hy), fun hc' => hFsep f hf (Or.inr ⟨hc', Or.inl (hFL f hf)⟩)⟩
  have hPd : ∀ z ∈ P, z ∉ appVerts J R := fun z hz => hFL z (hPF z hz)
  have hp₁ : p₁ ∈ P := List.mem_of_head? h₁
  have hp₂ : p₂ ∈ P := List.mem_of_getLast? h₂
  have hr₁m : r₁ ∈ R c₁ c₂ := List.mem_of_head? hr₁
  have hr₂m : r₂ ∈ R c₁ c₂ := List.mem_of_getLast? hr₂
  have hr12 : r₁ ≠ r₂ := fun he =>
    head_ne_last (app_ip hR hc).2.1 (by omega) hr₁ (he ▸ hr₂)
  have hr₁N : r₁ ∈ appN J R c₁ := ⟨c₂, hc, hr₁⟩
  have hr₂N : r₂ ∈ appN J R c₂ := ⟨c₁, hc.symm, by rw [app_head_rev hR hc]; exact hr₂⟩
  have hr₂N1 : r₂ ∉ appN J R c₁ := by
    intro hN
    rcases memN_rung hR hc hr₂m hN with ⟨-, hh⟩ | ⟨he, -⟩
    · exact hr12 (Option.some_inj.mp (hr₁.symm.trans hh))
    · exact hc.ne he
  have hr₁N2 : r₁ ∉ appN J R c₂ := by
    intro hN
    rcases memN_rung hR hc hr₁m hN with ⟨he, -⟩ | ⟨-, hl⟩
    · exact hc.ne he.symm
    · exact hr12 (Option.some_inj.mp (hl.symm.trans hr₂))
  have hnd : ∀ f ∈ F, ¬ IsDominant J G R c₁ c₂ f := fun f hf =>
    not_dom_outside hYm hYne (hFs f hf).1 (hFs f hf).2
  have hN1 : ∀ x ∈ appN J R c₁, x ≠ r₁ → ∃ w, J.Adj c₁ w ∧ w ≠ c₂ ∧ (R c₁ w).head? = some x := by
    rintro x ⟨w, hw, hh⟩ hxr
    refine ⟨w, hw, ?_, hh⟩
    rintro rfl; exact hxr (Option.some_inj.mp (hh.symm.trans hr₁))
  have hN2 : ∀ x ∈ appN J R c₂, x ≠ r₂ → ∃ w, J.Adj c₂ w ∧ w ≠ c₁ ∧ (R c₂ w).head? = some x := by
    rintro x ⟨w, hw, hh⟩ hxr
    refine ⟨w, hw, ?_, hh⟩
    rintro rfl
    rw [app_head_rev hR hc] at hh
    exact hxr (Option.some_inj.mp (hh.symm.trans hr₂))
  have hYL : ∀ y ∈ Y, y ∉ appVerts J R := fun y hy => dom_not_mem hJ hR hc h3 (hYm.2.1 y hy)
  have hcase' : ((∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R c₁ c₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ R c₁ c₂)) ∨
           ((∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R c₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ appN J R c₂)) ∧
              P.length % 2 = (R c₁ c₂).length % 2) := by
    rcases hcase with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨-, hadj, -, -⟩ := h
      apply hnd p₁ (hPF p₁ hp₁)
      apply dom_of_sub (a := r₁) (b := r₂)
      · intro x hx hn; by_contra hxr
        exact hn (hadj x (Or.inl hx) hxr (fun hx2 => hr₂N1 (hx2 ▸ hx)))
      · intro x hx hn; by_contra hxr
        exact hn (hadj x (Or.inr hx) (fun hx1 => hr₁N2 (hx1 ▸ hx)) hxr)
    · exact absurd h.1 hr12
  have hfin : ∀ R' : W → W → List V, IsAppearance J G R' →
      (∀ u v, J.Adj u v → s(u, v) ≠ s(c₁, c₂) → R' u v = R u v) →
      Odd (R' c₁ c₂).length → 3 ≤ (R' c₁ c₂).length → IsMaxDomSet J G R' c₁ c₂ Y →
      (∀ z ∈ P, z ∈ R' c₁ c₂) → (∀ z ∈ R' c₁ c₂, z ∈ P ∨ z ∈ R c₁ c₂) →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
    intro R' hR' hag hodd' h3' hmax' hPin hsub
    have htT : t ∈ sideT J G R' c₁ c₂ Y := T_transfer hR hR' hc hag (fun z hz => by
      rcases hsub z hz with h | h
      · exact Or.inl (hPd z h)
      · exact Or.inr h) ht
    have hZS : {x | x ∈ P} ⊆ sideS J G R' c₁ c₂ Y := fun x hx =>
      ⟨hPin x hx, not_sep_of (hFs x (hPF x hx)).1 (hFs x (hPF x hx)).2⟩
    exact finishTS hG hJ hc hR' hodd' h3' hmax' hF hFs (fun x hx => hPF x hx) ⟨p₁, hp₁⟩ hZS hft
      htT hftt IH
  rcases hcase' with ha | hb'
  · 
    obtain ⟨R', hR', hag, hh', hPin, hpar, hsub', hA, -⟩ :=
      rung_replace_crst G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ r₁ r₂ hc hr₁ hr₂ (Or.inl ha)
    have hl' : (R' c₁ c₂).getLast? = some r₂ := hA ha
    have hodd' : Odd (R' c₁ c₂).length := odd_of_mod hpar hodd
    have h3' : 3 ≤ (R' c₁ c₂).length := three_of_odd
      (two_le_of_ne hh' hl' (fun he => hPd p₁ hp₁ (he ▸ ⟨c₁, c₂, hc, hr₂m⟩))) hodd'
    have hag' : ∀ u v, J.Adj u v → s(u, v) ≠ s(c₁, c₂) → R u v = R' u v :=
      fun u v h hne => (hag u v h hne).symm
    have hmax' : IsMaxDomSet J G R' c₁ c₂ Y :=
      ⟨hYm.1, fun y hy => dominance_transfer G hG J hJ R R' hR hR' c₁ c₂ hag c₁ c₂ hc hodd h3
          hodd' h3' (fun _ => Or.inl (hl'.trans hr₂.symm)) y (hYm.2.1 y hy),
        fun Y' hYY' hY'c hY'd => hYm.2.2 Y' hYY' hY'c (fun y hy =>
          dominance_transfer G hG J hJ R' R hR' hR c₁ c₂ hag' c₁ c₂ hc hodd' h3' hodd h3
            (fun _ => Or.inl (hr₂.trans hl'.symm)) y (hY'd y hy))⟩
    exact hfin R' hR' hag hodd' h3' hmax' hPin (fun z hz => by
      rcases hsub' z hz with h | h
      · exact Or.inl h
      · exact Or.inr h.1)
  · 
    obtain ⟨hq₁, hq₂, hPe, hPpar⟩ := hb'
    have hpp : p₁ ≠ p₂ := by
      intro he
      apply hnd p₁ (hPF p₁ hp₁)
      apply dom_of_sub (a := r₁) (b := r₂)
      · intro x hx hn; by_contra hxr; exact hn (hq₁ x hx hxr)
      · intro x hx hn; by_contra hxr; exact hn (he ▸ hq₂ x hx hxr)
    by_cases hNX : (∀ x ∈ appN J R c₁, x ≠ r₁ → IsCompleteTo G x Y) ∨
        (∀ x ∈ appN J R c₂, x ≠ r₂ → IsCompleteTo G x Y)
    swap
    · 
      push Not at hNX
      obtain ⟨⟨t₁, ht₁N, ht₁r, ht₁c⟩, ⟨t₂, ht₂N, ht₂r, ht₂c⟩⟩ := hNX
      obtain ⟨hcl1, hcl2⟩ := crst_7_5_claim1 G hG J hJ R hR c₁ c₂ hc hodd h3 Y hYm.1 hYm.2.1
      have hr₁c : IsCompleteTo G r₁ Y := by
        by_contra hn
        rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl1
        exact ht₁r (hcl1 ⟨ht₁N, ht₁c⟩ ⟨hr₁N, hn⟩)
      have hr₂c : IsCompleteTo G r₂ Y := by
        by_contra hn
        rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl2
        exact ht₂r (hcl2 ⟨ht₂N, ht₂c⟩ ⟨hr₂N, hn⟩)
      have hTmem : ∀ x c, x ∈ appN J R c → (c = c₁ ∨ c = c₂) → x ∉ R c₁ c₂ →
          ¬ IsCompleteTo G x Y → x ∈ sideT J G R c₁ c₂ Y := by
        rintro x c ⟨w, hw, hh⟩ - hxR hxc
        have hxL : x ∈ appVerts J R := ⟨c, w, hw, List.mem_of_head? hh⟩
        exact ⟨hxL, hxR, not_sep_of (fun hy => hYL x hy hxL) hxc⟩
      have ht₁T : t₁ ∈ sideT J G R c₁ c₂ Y := hTmem t₁ c₁ ht₁N (Or.inl rfl) (by
        intro hm
        rcases memN_rung hR hc hm ht₁N with ⟨-, hh⟩ | ⟨he, -⟩
        · exact ht₁r (Option.some_inj.mp (hh.symm.trans hr₁))
        · exact hc.ne he) ht₁c
      have ht₂T : t₂ ∈ sideT J G R c₁ c₂ Y := hTmem t₂ c₂ ht₂N (Or.inr rfl) (by
        intro hm
        rcases memN_rung hR hc hm ht₂N with ⟨he, -⟩ | ⟨-, hl⟩
        · exact hc.ne he.symm
        · exact ht₂r (Option.some_inj.mp (hl.symm.trans hr₂))) ht₂c
      have hfsP : fs ∉ P := by
        intro hfsP
        rcases hPe fs hfsP s ⟨c₁, c₂, hc, hs.1⟩ hfss with ⟨-, hsN⟩ | ⟨-, hsN⟩
        · rcases memN_rung hR hc hs.1 hsN with ⟨-, hh⟩ | ⟨he, -⟩
          · have : s = r₁ := Option.some_inj.mp (hh.symm.trans hr₁)
            exact hs.2 (sep_of_N (this ▸ hr₁c) (Or.inl hsN))
          · exact hc.ne he
        · rcases memN_rung hR hc hs.1 hsN with ⟨he, -⟩ | ⟨-, hl⟩
          · exact hc.ne he.symm
          · have : s = r₂ := Option.some_inj.mp (hl.symm.trans hr₂)
            exact hs.2 (sep_of_N (this ▸ hr₂c) (Or.inr hsN))
      obtain ⟨K, hKF, hKP, hfsK, hKc, -, k, hk, q, hq, hkq⟩ :=
        seg (Z := {x | x ∈ P}) hF (fun x hx => hPF x hx) ⟨p₁, hp₁⟩ hfs hfsP
      have hq' : q ∈ P := hq
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq'
      have hnd' := hP.2.1
      by_cases hq2 : q = p₂
      · have hF'c : IsConnectedSet G (K ∪ {p₂}) :=
          conn_union_adj hKc (conn_single p₂) hk (Set.mem_singleton p₂) (hq2 ▸ hkq)
        have hsub : K ∪ {p₂} ⊆ F := Set.union_subset hKF (by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hPF p₂ hp₂)
        have hlt : (K ∪ {p₂}).ncard < F.ncard := by
          apply Set.ncard_lt_ncard _ (Set.toFinite F)
          refine ⟨hsub, fun hsup => ?_⟩
          rcases hsup (hPF p₁ hp₁) with h | h
          · exact hKP p₁ h hp₁
          · exact hpp (Set.mem_singleton_iff.mp h)
        exact IH R (K ∪ {p₂}) hlt ⟨hR, hodd, h3, hYm, hF'c, fun x hx => hFsep x (hsub hx),
          ⟨fs, Or.inl hfsK, s, hs, hfss⟩,
          ⟨p₂, Or.inr (Set.mem_singleton p₂), t₂, ht₂T, hq₂ t₂ ht₂N ht₂r⟩⟩
      · have hi' : i + 1 < P.length := by
          by_contra hn
          have : i + 1 = P.length := by omega
          rw [← last_iff hnd' hi, hqi] at this
          exact hq2 (Option.some_inj.mp (this.symm.trans h₂))
        set Q : Set V := {x | x ∈ P.take (i + 1)}
        have hQc : IsConnectedSet G Q := conn_of_chain _ (chain_of_ip (ip_take hP (by omega)))
        have hqQ : q ∈ Q := by
          show q ∈ P.take (i + 1)
          rw [← hqi]; exact mem_take_of_get hi
        have hp₁Q : p₁ ∈ Q := by
          show p₁ ∈ P.take (i + 1)
          apply List.mem_of_head?
          rw [List.head?_take]; simpa using h₁
        have hF'c : IsConnectedSet G (K ∪ Q) := conn_union_adj hKc hQc hk hqQ hkq
        have hsub : K ∪ Q ⊆ F := Set.union_subset hKF (fun x hx =>
          hPF x (List.mem_of_mem_take hx))
        have hlt : (K ∪ Q).ncard < F.ncard := by
          apply Set.ncard_lt_ncard _ (Set.toFinite F)
          refine ⟨hsub, fun hsup => ?_⟩
          rcases hsup (hPF p₂ hp₂) with h | h
          · exact hKP p₂ h hp₂
          · exact not_mem_take_of_last hnd' hi' h₂ h
        exact IH R (K ∪ Q) hlt ⟨hR, hodd, h3, hYm, hF'c, fun x hx => hFsep x (hsub hx),
          ⟨fs, Or.inl hfsK, s, hs, hfss⟩,
          ⟨p₁, Or.inr hp₁Q, t₁, ht₁T, hq₁ t₁ ht₁N ht₁r⟩⟩
    have hPY : ∀ z ∈ P, z ∉ Y := fun z hz => (hFs z (hPF z hz)).1
    have hPX : ∀ z ∈ P, ¬ IsCompleteTo G z Y := fun z hz => (hFs z (hPF z hz)).2
    have hl : (R c₂ c₁).length = (R c₁ c₂).length := len_sym hR hc
    have hboth : (∀ x ∈ appN J R c₁, x ≠ r₁ → IsCompleteTo G x Y) ∧
        (∀ x ∈ appN J R c₂, x ≠ r₂ → IsCompleteTo G x Y) := by
      rcases hNX with h1 | h2
      · exact ⟨h1, crst_7_5_case2_complete G hG J hJ R hR c₁ c₂ hc hodd h3 r₁ r₂ hr₁ hr₂ Y
          hYm.1 hYm.2.1 P hP p₁ p₂ h₁ h₂ hpp hPd hPY hPX hq₁ hq₂ hPe h1⟩
      · refine ⟨crst_7_5_case2_complete G hG J hJ R hR c₂ c₁ hc.symm (hl ▸ hodd) (hl ▸ h3)
          r₂ r₁ (by rw [app_head_rev hR hc]; exact hr₂) (by rw [app_last_rev hR hc]; exact hr₁)
          Y hYm.1 (fun y hy => dom_swap.mp (hYm.2.1 y hy)) P.reverse (ip_reverse hP) p₂ p₁
          (by rw [List.head?_reverse]; exact h₂) (by rw [List.getLast?_reverse]; exact h₁)
          (Ne.symm hpp) (fun z hz => hPd z (List.mem_reverse.mp hz))
          (fun z hz => hPY z (List.mem_reverse.mp hz)) (fun z hz => hPX z (List.mem_reverse.mp hz))
          hq₂ hq₁ (fun z hz x hx hzx => (hPe z (List.mem_reverse.mp hz) x hx hzx).symm) h2, h2⟩
    obtain ⟨hX1, hX2⟩ := hboth
    have hnota : ¬ ((∀ x ∈ appN J R c₁, x ≠ r₁ → G.Adj p₁ x) ∧
        (∃ x ∈ R c₁ c₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
        ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
          (z = p₁ ∧ x ∈ appN J R c₁) ∨ (z = p₂ ∧ x ∈ R c₁ c₂)) := by
      rintro ⟨-, -, h3c⟩
      obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23⟩ := three_heads hJ hR hc.symm
      have hex : ∃ x ∈ appN J R c₂, x ≠ r₂ := by
        by_cases e1 : x₁ = r₂
        · exact ⟨x₂, hx₂, fun h => h12 (e1.trans h.symm)⟩
        · exact ⟨x₁, hx₁, e1⟩
      obtain ⟨x, hxN, hxr⟩ := hex
      obtain ⟨w, hw, hh⟩ := hxN
      have hxL : x ∈ appVerts J R := ⟨c₂, w, hw, List.mem_of_head? hh⟩
      have hxr1 : x ≠ r₁ := fun he => hr₁N2 (he ▸ ⟨w, hw, hh⟩)
      rcases h3c p₂ hp₂ x hxL hxr1 (hq₂ x ⟨w, hw, hh⟩ hxr) with ⟨he, -⟩ | ⟨-, hxR⟩
      · exact hpp he.symm
      · rcases memN_rung hR hc hxR ⟨w, hw, hh⟩ with ⟨he, -⟩ | ⟨-, hl'⟩
        · exact hc.ne he.symm
        · exact hxr (Option.some_inj.mp (hl'.symm.trans hr₂))
    obtain ⟨R', hR', hag, hh', hPin, hpar, -, -, hB⟩ :=
      rung_replace_crst G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ r₁ r₂ hc hr₁ hr₂
        (Or.inr (Or.inl ⟨hq₁, hq₂, hPe, hPpar⟩))
    have hRP : R' c₁ c₂ = P := hB hnota
    have hodd' : Odd (R' c₁ c₂).length := odd_of_mod hpar hodd
    have h3' : 3 ≤ (R' c₁ c₂).length := three_of_odd (by rw [hRP]; exact two_le_of_ne h₁ h₂ hpp) hodd'
    have hRP' : R' c₂ c₁ = P.reverse := by rw [app_rev hR' hc, hRP]
    have hN'1 : ∀ x ∈ appN J R' c₁, x = p₁ ∨ (x ∈ appN J R c₁ ∧ x ≠ r₁) := by
      rintro x ⟨w, hw, hh⟩
      by_cases hwc : w = c₂
      · subst hwc; left; rw [hRP, h₁] at hh; exact (Option.some_inj.mp hh).symm
      · right
        have hne : s(c₁, w) ≠ s(c₁, c₂) := by
          intro he; rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
          · exact hwc h
          · exact hc.ne h
        rw [hag c₁ w hw hne] at hh
        exact ⟨⟨w, hw, hh⟩, fun he => heads_ne hR hw hc hwc hh hr₁ he⟩
    have hN'2 : ∀ x ∈ appN J R' c₂, x = p₂ ∨ (x ∈ appN J R c₂ ∧ x ≠ r₂) := by
      rintro x ⟨w, hw, hh⟩
      by_cases hwc : w = c₁
      · subst hwc; left; rw [hRP', List.head?_reverse, h₂] at hh; exact (Option.some_inj.mp hh).symm
      · right
        have hne : s(c₂, w) ≠ s(c₁, c₂) := by
          intro he; rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
          · exact hc.ne h.symm
          · exact hwc h
        rw [hag c₂ w hw hne] at hh
        have hr₂' : (R c₂ c₁).head? = some r₂ := by rw [app_head_rev hR hc]; exact hr₂
        exact ⟨⟨w, hw, hh⟩, fun he => heads_ne hR hw hc.symm hwc hh hr₂' he⟩
    have hNN1 : ∀ x ∈ appN J R c₁, x ≠ r₁ → x ∈ appN J R' c₁ := by
      intro x hx hxr
      obtain ⟨w, hw, hwc, hh⟩ := hN1 x hx hxr
      have hne : s(c₁, w) ≠ s(c₁, c₂) := by
        intro he; rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hwc h
        · exact hc.ne h
      exact ⟨w, hw, by rw [hag c₁ w hw hne]; exact hh⟩
    have hNN2 : ∀ x ∈ appN J R c₂, x ≠ r₂ → x ∈ appN J R' c₂ := by
      intro x hx hxr
      obtain ⟨w, hw, hwc, hh⟩ := hN2 x hx hxr
      have hne : s(c₂, w) ≠ s(c₁, c₂) := by
        intro he; rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
        · exact hc.ne h.symm
        · exact hwc h
      exact ⟨w, hw, by rw [hag c₂ w hw hne]; exact hh⟩
    have hp₁N' : p₁ ∈ appN J R' c₁ := ⟨c₂, hc, by rw [hRP]; exact h₁⟩
    have hp₂N' : p₂ ∈ appN J R' c₂ := ⟨c₁, hc.symm, by rw [hRP', List.head?_reverse]; exact h₂⟩
    have hdom' : ∀ y ∈ Y, IsDominant J G R' c₁ c₂ y := by
      intro y hy
      apply dom_of_sub (a := p₁) (b := p₂)
      · intro x hx hn
        rcases hN'1 x hx with h | ⟨hxN, hxr⟩
        · exact h
        · exact absurd ((hX1 x hxN hxr) y hy).symm hn
      · intro x hx hn
        rcases hN'2 x hx with h | ⟨hxN, hxr⟩
        · exact h
        · exact absurd ((hX2 x hxN hxr) y hy).symm hn
    have hmax' : IsMaxDomSet J G R' c₁ c₂ Y := by
      refine ⟨hYm.1, hdom', fun Y' hYY' hY'c hY'd => hYm.2.2 Y' hYY' hY'c ?_⟩
      obtain ⟨hcl1, hcl2⟩ := crst_7_5_claim1 G hG J hJ R' hR' c₁ c₂ hc hodd' h3' Y' hY'c hY'd
      rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl1 hcl2
      have hp₁c : ¬ IsCompleteTo G p₁ Y' := fun h => hPX p₁ hp₁ (fun y hy => h y (hYY' hy))
      have hp₂c : ¬ IsCompleteTo G p₂ Y' := fun h => hPX p₂ hp₂ (fun y hy => h y (hYY' hy))
      intro y' hy'
      apply dom_of_sub (a := r₁) (b := r₂)
      · intro x hx hn; by_contra hxr
        have hxc : ¬ IsCompleteTo G x Y' := fun h => hn (h y' hy').symm
        have := hcl1 ⟨hNN1 x hx hxr, hxc⟩ ⟨hp₁N', hp₁c⟩
        obtain ⟨w, hw, hh⟩ := hx
        exact hPd p₁ hp₁ (this ▸ ⟨c₁, w, hw, List.mem_of_head? hh⟩)
      · intro x hx hn; by_contra hxr
        have hxc : ¬ IsCompleteTo G x Y' := fun h => hn (h y' hy').symm
        have := hcl2 ⟨hNN2 x hx hxr, hxc⟩ ⟨hp₂N', hp₂c⟩
        obtain ⟨w, hw, hh⟩ := hx
        exact hPd p₂ hp₂ (this ▸ ⟨c₂, w, hw, List.mem_of_head? hh⟩)
    exact hfin R' hR' hag hodd' h3' hmax' (fun z hz => by rw [hRP]; exact hz)
      (fun z hz => Or.inl (by rw [hRP] at hz; exact hz))
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace S58F
variable {W V : Type*}
section
variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {J : SimpleGraph W} {G : SimpleGraph V} {Y : Set V}
theorem step (hG : IsBerge G) (hJ : IsThreeConn J) (hYne : Y.Nonempty) {c₁ c₂ : W}
    (hc : J.Adj c₁ c₂) {R : W → W → List V} {F : Set V} (h : C2Hyp G J Y c₁ c₂ R F)
    (IH : ∀ R'' F', F'.ncard < F.ncard → C2Hyp G J Y c₁ c₂ R'' F' →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  by_cases hFL : ∀ f ∈ F, f ∉ appVerts J R
  swap
  · exact reduce_goal hG hJ hc h IH hFL
  have h0 := h
  obtain ⟨hR, hodd, h3, hYm, hF, hFsep, ⟨fs, hfs, s, hs, hfss⟩, ⟨ft, hft, t, ht, hftt⟩⟩ := h
  have hFs : ∀ f ∈ F, f ∉ Y ∧ ¬ IsCompleteTo G f Y := fun f hf =>
    ⟨fun hy => hFsep f hf (Or.inl hy), fun hc' => hFsep f hf (Or.inr ⟨hc', Or.inl (hFL f hf)⟩)⟩
  have hnm : ∀ f ∈ F, ¬ IsMajor J G (appS R) (appN J R) f := fun f hf hm =>
    not_dom_outside hYm hYne (hFs f hf).1 (hFs f hf).2 (major_dom hR hm)
  have hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)) := by
    have hsA : s ∈ attachments G F (appVerts J R) := ⟨⟨c₁, c₂, hc, hs.1⟩, fs, hfs, hfss⟩
    have htA : t ∈ attachments G F (appVerts J R) := ⟨ht.1, ft, hft, hftt⟩
    have hst : s ≠ t := fun he => ht.2.1 (he ▸ hs.1)
    rintro (⟨v, hv⟩ | ⟨u, v, huv, hsub⟩)
    · have hsv := hv hsA
      have htv := hv htA
      obtain ⟨hcl1, hcl2⟩ := crst_7_5_claim1 G hG J hJ R hR c₁ c₂ hc hodd h3 Y hYm.1 hYm.2.1
      rw [Set.ncard_le_one_iff (Set.toFinite _)] at hcl1 hcl2
      rcases memN_rung hR hc hs.1 hsv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hst (hcl1 ⟨hsv, fun h => hs.2 (sep_of_N h (Or.inl hsv))⟩
          ⟨htv, fun h => ht.2.2 (sep_of_N h (Or.inl htv))⟩)
      · exact hst (hcl2 ⟨hsv, fun h => hs.2 (sep_of_N h (Or.inr hsv))⟩
          ⟨htv, fun h => ht.2.2 (sep_of_N h (Or.inr htv))⟩)
    · have hsuv : s ∈ R u v := hsub hsA
      have htuv : t ∈ R u v := hsub htA
      rcases Sym2.eq_iff.mp (same_rung hR huv hc hsuv hs.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht.2.1 htuv
      · exact ht.2.1 ((app_mem_rev hR huv).mpr htuv)
  obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, hout⟩ := crst_5_8 G hG J hJ R hR F hF hFL hnl hnm
  rcases hout with ⟨d₁, d₂, hd₁, hd₂, hnb, hq₁, hq₂, hoth⟩ |
      ⟨b₁, b₂, r₁, r₂, hb, hr₁, hr₂, hcase⟩
  · left
    exact outcome1_enlargement G hG J hJ R hR (nondeg hR hc hodd h3) P hP
      (fun z hz => hFL z (hPF z hz)) p₁ p₂ h₁ h₂ d₁ d₂ hd₁ hd₂ hnb hq₁ hq₂ hoth
  by_cases hbe : s(b₁, b₂) = s(c₁, c₂)
  · rcases Sym2.eq_iff.mp hbe with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · subst e1; subst e2
      exact stepB hG hJ hYne hb h0 IH hFL P hP hPF p₁ p₂ h₁ h₂ r₁ r₂ hr₁ hr₂ hcase
    · subst e1; subst e2
      exact stepB hG hJ hYne hb (hyp_swap hc h0)
        (fun R'' F' hlt h' => IH R'' F' hlt (hyp_swap hb h')) (fun f hf => hFL f hf)
        P hP hPF p₁ p₂ h₁ h₂ r₁ r₂ hr₁ hr₂ hcase
  · exact stepA hG hJ hc h0 IH hFL P hP hPF p₁ p₂ h₁ h₂ b₁ b₂ r₁ r₂ hb hr₁ hr₂ hcase hbe
theorem claim2_main (hG : IsBerge G) (hJ : IsThreeConn J) (hYne : Y.Nonempty) {c₁ c₂ : W}
    (hc : J.Adj c₁ c₂) : ∀ (n : ℕ) (R : W → W → List V) (F : Set V), F.ncard = n →
      C2Hyp G J Y c₁ c₂ R F →
      EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R F hn h
    exact step hG hJ hYne hc h (fun R'' F' hlt h' => ih F'.ncard (hn ▸ hlt) R'' F' rfl h')
end
end S58F
open StrongPerfectGraph.Main SPGT SPGT.S58 S58F
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (Y : Set V) (hYne : Y.Nonempty) (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hY : IsMaxDomSet J G R c₁ c₂ Y) (F : Set V) (hF : IsConnectedSet G F)
    (hFsep : ∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ Y)
    (hFS : ∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ Y, G.Adj f s)
    (hFT : ∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ Y, G.Adj f t) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G :=
  claim2_main hG hJ hYne hc F.ncard R F rfl ⟨hR, hodd, h3, hY, hF, hFsep, hFS, hFT⟩
