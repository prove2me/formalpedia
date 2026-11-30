-- Prove2me | Definitions.hex_a5.hex_28.Def_SPGT_EPLib1
-- name    : SPGT_EPLib1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:20:03.88579+00:00
-- url     : https://prove2.me/theorems/a528168d-30b0-5bb8-95af-7b133a38d8b7
-- title:
--   Even pairs §3 library, part 1 (setup, 3.1–3.4)
-- statement:
--   Library chunk for the formalization of Section 3 of Chudnovsky–Seymour, *Even pairs in Berge graphs* (JCTB 2009): every graph $G$ such that neither $G$ nor $\overline{G}$ contains a long prism, a double diamond, or an odd wheel (in the sense of CRST, hypothesis $F_7$) admits a star cutset, an even pair, a dominant pair, or is complete.
--
--   The chunks of this chain (namespace `SPGT.EP`) contain, in order: list/hole utilities and the long-prism constructions from three paths; heredity of the $F_7$ hypotheses under induced subgraphs; the setting of Section 3 (a maximal anticonnected set $T$ with $N(T)$ not a clique, statements 3.1–3.3); the case of an odd outer path (statement 3.4); the case where all outer paths are even (statement 3.5); and the induction on $|V(G)|$ that assembles the main theorem.
--
--   CRST 15.7 (a hole and an antihole of length at least 5 in a graph satisfying $F_6$ share at most two vertices) is not imported here; it enters as an explicit hypothesis `K157`, so that the chain only depends on proved platform results (CRST 17.1, 17.2 and the Roussel–Rubio library).
--
--   **Formalization Note** These chunks contain auxiliary lemmas only; the final statement `SPGT.EP.impoverished` takes `K157` as an argument.
-- source:
--   Chudnovsky–Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009), Section 3 (statements 3.1–3.5 and the proof of 1.4); https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_5a.hex_a5.Thm_SPGT_crst_17_1
import Theorems.hex_14.hex_63.Thm_SPGT_crst_17_2
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem mem_range_map {c : ℕ → V} {m : ℕ} {v : V} :
    v ∈ (List.range m).map c ↔ ∃ t, t < m ∧ c t = v := by
  simp [List.mem_map, List.mem_range]
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem F7.berge {G : SimpleGraph V} (h : F7 G) : IsBerge G := h.1.1.1.1
theorem F7.noLP {G : SimpleGraph V} (h : F7 G) : ¬ ContainsLongPrism G := h.1.1.2.1
theorem F7.noOW {G : SimpleGraph V} (h : F7 G) : ¬ ContainsOddWheel G := h.2.1
def Conn (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, (Hgraph G X).Reachable u v
theorem Conn.singleton (G : SimpleGraph V) (x : V) : Conn G {x} := by
  intro u hu v hv
  simp only [Finset.mem_singleton] at hu hv
  subst hu; subst hv; rfl
theorem Conn.union [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V} (hX : Conn G X)
    (hY : Conn G Y) (x y : V) (hx : x ∈ X) (hy : y ∈ Y) (hxy : x = y ∨ G.Adj x y) :
    Conn G (X ∪ Y) := by
  have hXY : (Hgraph G (X ∪ Y)).Reachable x y := by
    rcases hxy with rfl | hadj
    · rfl
    · exact SimpleGraph.Adj.reachable
        ⟨hadj, Finset.mem_union_left _ hx, Finset.mem_union_right _ hy⟩
  have hX' : ∀ u ∈ X, (Hgraph G (X ∪ Y)).Reachable u x := fun u hu =>
    reach_mono G Finset.subset_union_left (hX u hu x hx)
  have hY' : ∀ u ∈ Y, (Hgraph G (X ∪ Y)).Reachable u y := fun u hu =>
    reach_mono G Finset.subset_union_right (hY u hu y hy)
  intro u hu v hv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact (hX' u hu).trans (hX' v hv).symm
  · exact (hX' u hu).trans (hXY.trans (hY' v hv).symm)
  · exact (hY' u hu).trans (hXY.symm.trans (hX' v hv).symm)
  · exact (hY' u hu).trans (hY' v hv).symm
theorem Conn.congr {G : SimpleGraph V} {X Y : Finset V} (h : X = Y) (hX : Conn G X) :
    Conn G Y := h ▸ hX
theorem Conn.insert [DecidableEq V] {G : SimpleGraph V} {X : Finset V} (hX : Conn G X) (v x : V)
    (hx : x ∈ X) (hvx : G.Adj v x) : Conn G (insert v X) := by
  have := Conn.union (Conn.singleton G v) hX v x (by simp) hx (Or.inr hvx)
  simpa using this
theorem Conn.walk [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V} {i j : ℕ}
    (hs : ∀ t, i ≤ t → t < j → G.Adj (p t) (p (t + 1))) :
    Conn G ((Finset.Icc i j).image p) := by
  have key : ∀ t, i ≤ t → t ≤ j → (Hgraph G ((Finset.Icc i j).image p)).Reachable (p i) (p t) := by
    intro t ht1 ht2
    induction t with
    | zero =>
      have : i = 0 := by omega
      subst this; rfl
    | succ n ih =>
      by_cases hn : i ≤ n
      · refine (ih hn (by omega)).trans (SimpleGraph.Adj.reachable
          (show (Hgraph G ((Finset.Icc i j).image p)).Adj (p n) (p (n + 1)) from
            ⟨hs n hn (by omega), ?_, ?_⟩))
        · exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, by omega⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, ht2⟩, rfl⟩
      · have : i = n + 1 := by omega
        subst this; rfl
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_Icc] at ha hb
  exact (key a ha.1 ha.2).symm.trans (key b hb.1 hb.2)
theorem Conn.ip [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V} {k i j : ℕ} (hp : IP G p k)
    (hj : j ≤ k) : Conn G ((Finset.Icc i j).image p) :=
  Conn.walk (fun t h1 h2 => (hp.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl))
theorem isConnectedSet_of_conn {G : SimpleGraph V} {X : Finset V} (h : Conn G X) :
    IsConnectedSet G (X : Set V) := by
  intro u hu v hv
  have hr := h u hu v hv
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w, Relation.ReflTransGen (Hgraph G X).Adj u w → ∀ hw : w ∈ (X : Set V),
      (G.induce (X : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro w hw
    induction hw with
    | refl => intro _; rfl
    | tail _ hbc ih =>
      intro hc
      exact (ih hbc.2.1).trans (SimpleGraph.Adj.reachable hbc.1)
  exact key v hr hv
theorem conn_of_AC {G : SimpleGraph V} {X : Finset V} (h : AC G X) : Conn Gᶜ X := h.2
theorem AC_of_conn {G : SimpleGraph V} {X : Finset V} (hne : X.Nonempty) (h : Conn Gᶜ X) :
    AC G X := ⟨hne, h⟩
theorem path_through [DecidableEq V] {H : SimpleGraph V} {F : Finset V} (hF : Conn H F)
    {u w f g : V} (hu : u ∉ F) (hw : w ∉ F) (huw : u ≠ w) (hnadj : ¬ H.Adj u w) (hf : f ∈ F)
    (hg : g ∈ F) (huf : H.Adj u f) (hwg : H.Adj w g) :
    ∃ ℓ q, IP H q ℓ ∧ q 0 = u ∧ q ℓ = w ∧ 2 ≤ ℓ ∧ ∀ t, 0 < t → t < ℓ → q t ∈ F := by
  set S : Finset V := insert u (insert w F) with hS
  have hFS : F ⊆ S := fun x hx => by simp [hS, hx]
  have huS : u ∈ S := by simp [hS]
  have hwS : w ∈ S := by simp [hS]
  have hr : (Hgraph H S).Reachable u w := by
    have e1 : (Hgraph H S).Adj u f := ⟨huf, huS, hFS hf⟩
    have e2 : (Hgraph H S).Adj g w := ⟨hwg.symm, hFS hg, hwS⟩
    exact e1.reachable.trans ((reach_mono H hFS (hF f hf g hg)).trans e2.reachable)
  obtain ⟨ℓ, q, hq, hq0, hqℓ, hqS⟩ := exists_induced_path H S huS hwS hr
  have hℓ : 2 ≤ ℓ := by
    by_contra hlt
    interval_cases ℓ
    · exact huw (hq0.symm.trans hqℓ)
    · exact hnadj (by rw [← hq0, ← hqℓ]; exact (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
  refine ⟨ℓ, q, hq, hq0, hqℓ, hℓ, fun t h1 h2 => ?_⟩
  have hm := hqS t h2.le
  rcases Finset.mem_insert.mp hm with h | h
  · exact absurd (hq.inj t 0 h2.le (Nat.zero_le _) (h.trans hq0.symm)) (by omega)
  rcases Finset.mem_insert.mp h with h | h
  · exact absurd (hq.inj t ℓ h2.le le_rfl (h.trans hqℓ.symm)) (by omega)
  · exact h
open Classical in
noncomputable def comp (G : SimpleGraph V) (R : Finset V) (v0 : V) : Finset V :=
  R.filter (fun v => (Hgraph G R).Reachable v0 v)
theorem mem_comp {G : SimpleGraph V} {R : Finset V} {v0 v : V} :
    v ∈ comp G R v0 ↔ v ∈ R ∧ (Hgraph G R).Reachable v0 v := by
  classical
  unfold comp
  simp [Finset.mem_filter]
theorem comp_self {G : SimpleGraph V} {R : Finset V} {v0 : V} (h : v0 ∈ R) :
    v0 ∈ comp G R v0 := mem_comp.mpr ⟨h, SimpleGraph.Reachable.refl _⟩
theorem comp_sub {G : SimpleGraph V} {R : Finset V} {v0 v : V} (h : v ∈ comp G R v0) : v ∈ R :=
  (mem_comp.mp h).1
theorem comp_closed {G : SimpleGraph V} {R : Finset V} {v0 v w : V} (hv : v ∈ comp G R v0)
    (hw : w ∈ R) (hadj : G.Adj v w) : w ∈ comp G R v0 := by
  obtain ⟨hvR, hr⟩ := mem_comp.mp hv
  exact mem_comp.mpr ⟨hw, hr.trans (SimpleGraph.Adj.reachable ⟨hadj, hvR, hw⟩)⟩
theorem comp_conn {G : SimpleGraph V} {R : Finset V} {v0 : V} : Conn G (comp G R v0) := by
  have key : ∀ v ∈ comp G R v0, (Hgraph G (comp G R v0)).Reachable v0 v := by
    intro v hv
    obtain ⟨hvR, hr⟩ := mem_comp.mp hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have : ∀ w, Relation.ReflTransGen (Hgraph G R).Adj v0 w → w ∈ comp G R v0 →
        (Hgraph G (comp G R v0)).Reachable v0 w := by
      intro w hw
      induction hw with
      | refl => intro _; rfl
      | tail hab hbc ih =>
        rename_i b c
        intro hc
        have hb : b ∈ comp G R v0 := mem_comp.mpr ⟨hbc.2.1,
          (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
        exact (ih hb).trans (SimpleGraph.Adj.reachable ⟨hbc.1, hb, hc⟩)
    exact this v hr hv
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem starCutset_of_sep {G : SimpleGraph V} (C : Finset V) (c : V) (hc : c ∈ C)
    (hcadj : ∀ x ∈ C, x ≠ c → G.Adj c x) (F : Finset V) (u w : V) (hu : u ∈ F) (hw : w ∉ F)
    (huC : u ∉ C) (hwC : w ∉ C) (hFC : ∀ x ∈ F, x ∉ C)
    (hsep : ∀ x ∈ F, ∀ y, y ∉ C → G.Adj x y → y ∈ F) : AdmitsStarCutset G := by
  refine ⟨(C : Set V), ⟨c, hc, fun x hx hxc => hcadj x hx hxc⟩, fun hconn => ?_⟩
  have hr := hconn u (by simpa using huC) w (by simpa using hwC)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ z, Relation.ReflTransGen (G.induce ((C : Set V)ᶜ)).Adj ⟨u, by simpa using huC⟩ z →
      z.1 ∈ F := by
    intro z hz
    induction hz with
    | refl => exact hu
    | @tail b c' _ hbc ih =>
      exact hsep b.1 ih c'.1 (fun h => c'.2 (Finset.mem_coe.mpr h)) hbc
  exact hw (key _ hr)
theorem star_of_comp [Fintype V] [DecidableEq V] {G : SimpleGraph V} (K : Finset V) (v0 : V)
    (hv0 : v0 ∉ K) (y z : V) (hy : y ∈ K) (hz : z ∈ K) (hzy : z ≠ y)
    (hzY : ∀ f ∈ comp G Kᶜ v0, ¬ G.Adj z f)
    (hyY : ∀ x ∈ K, x ≠ y → (∃ f ∈ comp G Kᶜ v0, G.Adj x f) → G.Adj y x) :
    AdmitsStarCutset G := by
  classical
  set F := comp G Kᶜ v0 with hF
  set C : Finset V := insert y (K.filter (fun x => ∃ f ∈ F, G.Adj x f)) with hC
  have hFK : ∀ x ∈ F, x ∉ K := fun x hx => by simpa using comp_sub hx
  refine starCutset_of_sep C y (by simp [hC]) ?_ F v0 z (comp_self (by simpa using hv0))
    (fun h => hFK z h hz) ?_ ?_ ?_ ?_
  · intro x hx hxy
    rcases Finset.mem_insert.mp hx with h | h
    · exact absurd h hxy
    · obtain ⟨hxK, hxa⟩ := Finset.mem_filter.mp h
      exact hyY x hxK hxy hxa
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv0 (h ▸ hy)
    · exact hv0 (Finset.mem_filter.mp h).1
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzy h
    · obtain ⟨-, f, hf, hzf⟩ := Finset.mem_filter.mp h
      exact hzY f hf hzf
  · intro x hx h
    rcases Finset.mem_insert.mp h with h | h
    · exact hFK x hx (h ▸ hy)
    · exact hFK x hx (Finset.mem_filter.mp h).1
  · intro x hx w hw hxw
    by_cases hwK : w ∈ K
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwK, x, hx, hxw.symm⟩)) hw
    · exact comp_closed hx (by simpa using hwK) hxw
theorem evenPair_of_IP {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (h : ∀ k p, IP G p k → p 0 = x → p k = y → Even k) : IsEvenPair G x y := by
  refine ⟨hxy, hn, fun P hP h0 hl => ?_⟩
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hp0 : P.getD 0 x = x := getD_of_getElem? (by rwa [← List.head?_eq_getElem?])
  have hpk : P.getD (P.length - 1) x = y :=
    getD_of_getElem? (by rw [← List.getLast?_eq_getElem?]; exact hl)
  exact h _ _ (IP_of_isInducedPath hP x) hp0 hpk
theorem ip_reachable {G : SimpleGraph V} {p : ℕ → V} {k : ℕ} (hp : IP G p k) :
    G.Reachable (p 0) (p k) := by
  have : ∀ t, t ≤ k → G.Reachable (p 0) (p t) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ n ih =>
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        ((hp.adj n (n + 1) (by omega) ht).mpr (Or.inl rfl)))
  exact this k le_rfl
theorem evenPair_of_not_reachable {G : SimpleGraph V} {x y : V} (h : ¬ G.Reachable x y) :
    IsEvenPair G x y := by
  refine evenPair_of_IP (fun hxy => h (hxy ▸ SimpleGraph.Reachable.refl _))
    (fun ha => h ha.reachable) (fun k p hp h0 hk => ?_)
  exact absurd (h0 ▸ hk ▸ ip_reachable hp) h
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem head_range_map (q : ℕ → V) (n : ℕ) : ((List.range (n + 1)).map q).head? = some (q 0) := by
  rw [List.head?_map, List.head?_range]; rfl
theorem last_range_map (q : ℕ → V) (n : ℕ) :
    ((List.range (n + 1)).map q).getLast? = some (q n) := by
  rw [List.getLast?_map, List.getLast?_range]; rfl
theorem longPrism_of_IP {H : SimpleGraph V} (p : Fin 3 → ℕ → V) (k : Fin 3 → ℕ)
    (hp : ∀ i, IP H (p i) (k i)) (hk1 : ∀ i, 1 ≤ k i) (hlong : ∃ i, 2 ≤ k i)
    (hd : ∀ i j, i < j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hadj : ∀ i j, i < j → ∀ s t, s ≤ k i → t ≤ k j →
      (H.Adj (p i s) (p j t) ↔ ((s = 0 ∧ t = 0) ∨ (s = k i ∧ t = k j)))) :
    ContainsLongPrism H := by
  have hd' : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t := by
    intro i j hij s t hs ht
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h s t hs ht
    · exact fun e => hd j i h t s ht hs e.symm
  have hadj' : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (H.Adj (p i s) (p j t) ↔ ((s = 0 ∧ t = 0) ∨ (s = k i ∧ t = k j))) := by
    intro i j hij s t hs ht
    rcases lt_or_gt_of_ne hij with h | h
    · exact hadj i j h s t hs ht
    · rw [H.adj_comm, hadj j i h t s ht hs]; tauto
  refine ⟨fun i => (List.range (k i + 1)).map (p i), ⟨fun i => ⟨isInducedPath_of_IP (hp i), ?_⟩,
    ?_, ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_range]; have := hk1 i; omega
  · intro i j hij x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_range_map.mp hx
    obtain ⟨t, ht, hts⟩ := mem_range_map.mp hx'
    exact hd' i j hij s t (by omega) (by omega) hts.symm
  · intro i j hij x hx y hy
    obtain ⟨s, hs, rfl⟩ := mem_range_map.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hy
    rw [hadj' i j hij s t (by omega) (by omega), head_range_map, head_range_map, last_range_map,
      last_range_map]
    simp only [Option.some.injEq]
    have e1 : p i 0 = p i s ↔ s = 0 :=
      ⟨fun e => ((hp i).inj 0 s (Nat.zero_le _) (by omega) e).symm, fun e => by rw [e]⟩
    have e2 : p j 0 = p j t ↔ t = 0 :=
      ⟨fun e => ((hp j).inj 0 t (Nat.zero_le _) (by omega) e).symm, fun e => by rw [e]⟩
    have e3 : p i (k i) = p i s ↔ s = k i :=
      ⟨fun e => ((hp i).inj (k i) s le_rfl (by omega) e).symm, fun e => by rw [e]⟩
    have e4 : p j (k j) = p j t ↔ t = k j :=
      ⟨fun e => ((hp j).inj (k j) t le_rfl (by omega) e).symm, fun e => by rw [e]⟩
    rw [e1, e2, e3, e4]
  · obtain ⟨i, hi⟩ := hlong
    exact ⟨i, by simp only [List.length_map, List.length_range]; omega⟩
theorem pair2_IP {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : IP H (pair2 x y) 1 := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all [h.ne]
  · interval_cases i <;> interval_cases j <;> simp_all [h.symm]
theorem longPrism_of_leap {H : SimpleGraph V} {X : Finset V} {p : ℕ → V} {k : ℕ}
    (hp : IP H p k) (hk : 5 ≤ k) (hpX : ∀ i, i ≤ k → p i ∉ X) {a b : V}
    (hl : Leap H X p k a b) : ContainsLongPrism H := by
  obtain ⟨haX, hbX, hab, hnab, hA, hB⟩ := hl
  have ha0 : H.Adj a (p 0) := (hA 0 (by omega)).mpr (Or.inl rfl)
  have hak : H.Adj a (p k) := (hA k le_rfl).mpr (Or.inr (Or.inr rfl))
  have hbk : H.Adj b (p k) := (hB k le_rfl).mpr (Or.inr (Or.inr rfl))
  have hb0 : H.Adj b (p 0) := (hB 0 (by omega)).mpr (Or.inl rfl)
  have hpa : ∀ t, t ≤ k → p t ≠ a := fun t ht e => hpX t ht (e ▸ haX)
  have hpb : ∀ t, t ≤ k → p t ≠ b := fun t ht e => hpX t ht (e ▸ hbX)
  have hP1 : IP H (pair2 a (p k)) 1 := pair2_IP hak
  have hP2 : IP H (pair2 (p 0) b) 1 := pair2_IP hb0.symm
  have hP3 : IP H (fun t => p (1 + t)) (k - 1 - 1) := hp.sub 1 (k - 1) (by omega) (by omega)
  refine longPrism_of_IP ![pair2 a (p k), pair2 (p 0) b, fun t => p (1 + t)] ![1, 1, k - 1 - 1]
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simp <;> omega)
    ⟨2, by simp; omega⟩ ?_ ?_
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · interval_cases s <;> interval_cases t <;> simp
      · exact (hpa 0 (by omega)).symm
      · exact hab
      · exact fun e => by have := hp.inj k 0 le_rfl (by omega) e; omega
      · exact (hpb k le_rfl)
    · interval_cases s <;> simp
      · exact (hpa (1 + t) (by omega)).symm
      · exact fun e => by have := hp.inj k (1 + t) le_rfl (by omega) e; omega
    · interval_cases s <;> simp
      · exact fun e => by have := hp.inj 0 (1 + t) (by omega) (by omega) e; omega
      · exact (hpb (1 + t) (by omega)).symm
  · intro i j hij s t hs ht
    fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢
    · interval_cases s <;> interval_cases t <;> simp [ha0, hnab, hbk.symm]
      rw [hp.adj k 0 le_rfl (by omega)]; omega
    · interval_cases s <;> simp
      · rw [hA (1 + t) (by omega)]; omega
      · rw [hp.adj k (1 + t) le_rfl (by omega)]; omega
    · interval_cases s <;> simp
      · rw [hp.adj 0 (1 + t) (by omega) (by omega)]; omega
      · rw [hB (1 + t) (by omega)]; omega
theorem rr21 {H : SimpleGraph V} (hB : IsBerge H) (hLP : ¬ ContainsLongPrism H)
    {X : Finset V} (hX : AC H X) {p : ℕ → V} {k : ℕ} (hp : IP H p k) (hk : Odd k) (hk3 : 3 ≤ k)
    (hpX : ∀ i, i ≤ k → p i ∉ X) (h0 : XC H X (p 0)) (hkX : XC H X (p k))
    (hint : ∀ i, 0 < i → i < k → ¬ XC H X (p i)) :
    k = 3 ∧ ∀ v, XC H X v → ∃ t, 0 < t ∧ t < k ∧ H.Adj v (p t) := by
  have hno : ¬ ∃ i, i < k ∧ XC H X (p i) ∧ XC H X (p (i + 1)) := by
    rintro ⟨i, hik, hi, hi1⟩
    by_cases h : i = 0
    · subst h; exact hint 1 (by omega) (by omega) hi1
    · exact hint i (by omega) hik hi
  have hout := wonderful hB hX k p hp hk hpX h0 hkX
  refine ⟨?_, fun v hv => corollary_2_1 hB hX hp hk hpX h0 hkX hno hv⟩
  rcases hout with h1 | ⟨hk5, a, b, hl⟩ | ⟨hk3', _⟩
  · exact absurd h1 hno
  · exact absurd (longPrism_of_leap hp hk5 hpX hl) hLP
  · exact hk3'
theorem IHole.apex {H : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (h : IP H q ℓ) (hℓ : 2 ≤ ℓ) (z : V)
    (hz : ∀ t, t ≤ ℓ → z ≠ q t) (h0 : H.Adj z (q 0)) (hl : H.Adj z (q ℓ))
    (hm : ∀ t, 0 < t → t < ℓ → ¬ H.Adj z (q t)) :
    IHole H (app q ℓ (fun _ => z)) (ℓ + 2) := by
  have hz' : ∀ i j, i ≤ ℓ → j ≤ 0 → q i ≠ (fun _ : ℕ => z) j := fun i j hi hj hh =>
    hz i hi hh.symm
  have hc : ∀ i j, i ≤ ℓ → j ≤ 0 → (H.Adj (q i) ((fun _ : ℕ => z) j) ↔
      ((i = ℓ ∧ j = 0) ∨ (i = 0 ∧ j = 0))) := by
    intro i j hi hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only
    rw [H.adj_comm]
    constructor
    · intro hadj
      by_cases hi0 : i = 0
      · exact Or.inr ⟨hi0, trivial⟩
      · by_cases hil : i = ℓ
        · exact Or.inl ⟨hil, trivial⟩
        · exact absurd hadj (hm i (by omega) (by omega))
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hl
      · exact h0
  exact hole_of_append h (IP.single H z) hz' hc (by omega)
theorem app_last (q : ℕ → V) (ℓ : ℕ) (z : V) : app q ℓ (fun _ => z) (ℓ + 1) = z := by
  rw [app_gt (by omega)]
def K157 (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V), F6 G → ∀ C D : List V, IsHole G C → 5 ≤ C.length → IsHole Gᶜ D →
    5 ≤ D.length → {v | v ∈ C ∧ v ∈ D}.ncard ≤ 2
theorem no_hole_antihole3 [Fintype V] [DecidableEq V] (hK : K157 V) {G : SimpleGraph V} (hG : F6 G)
    {c : ℕ → V} {m : ℕ} (hc : IHole G c m) (hm : 5 ≤ m) {d : ℕ → V} {m' : ℕ}
    (hd : IHole Gᶜ d m') (hm' : 5 ≤ m') (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (∃ i, i < m ∧ c i = x) ∧ ∃ j, j < m' ∧ d j = x)
    (hy : (∃ i, i < m ∧ c i = y) ∧ ∃ j, j < m' ∧ d j = y)
    (hz : (∃ i, i < m ∧ c i = z) ∧ ∃ j, j < m' ∧ d j = z) : False := by
  have h := hK G hG _ _ (isHole_of_IHole hc) (by simpa using hm) (isHole_of_IHole hd)
    (by simpa using hm')
  have hsub : ({x, y, z} : Set V) ⊆
      {v | v ∈ (List.range m).map c ∧ v ∈ (List.range m').map d} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [Set.mem_setOf_eq, mem_range_map]
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have h3 : ({x, y, z} : Set V).ncard = 3 := Set.ncard_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega
theorem no_catch3 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F7 G) (x y z : V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) (F : Finset V) (hF : Conn G F)
    (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F) (hcx : ∃ w ∈ F, G.Adj x w)
    (hcy : ∃ w ∈ F, G.Adj y w) (hcz : ∃ w ∈ F, G.Adj z w)
    (hone : ∀ w ∈ F, (G.Adj x w → ¬ G.Adj y w ∧ ¬ G.Adj z w) ∧ (G.Adj y w → ¬ G.Adj z w))
    (fx fy : V) (hfx : ∀ w ∈ F, G.Adj x w → w = fx) (hfy : ∀ w ∈ F, G.Adj y w → w = fy)
    (hfxy : ¬ G.Adj fx fy) : False := by
  have ha : ∀ i j, i ≠ j → G.Adj (![x, y, z] i) (![x, y, z] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hxy.symm, hxz.symm, hyz.symm]
  rcases crst_17_1 G hG ![x, y, z] ha (F : Set V) (isConnectedSet_of_conn hF)
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa) with
    ⟨b, hbF, hbt, hbadj⟩ | ⟨f, hf, i, j, hij, hfi, hfj⟩
  · have e0 := hfx (b 0) (by simpa using hbF 0) (by simpa using (hbadj 0 0).mpr rfl)
    have e1 := hfy (b 1) (by simpa using hbF 1) (by simpa using (hbadj 1 1).mpr rfl)
    exact hfxy (e0 ▸ e1 ▸ hbt 0 1 (by decide))
  · have hf' : f ∈ F := by simpa using hf
    have h := hone f hf'
    fin_cases i <;> fin_cases j <;> simp at hij hfi hfj <;>
      first
      | exact (h.1 hfi.symm).1 hfj.symm
      | exact (h.1 hfi.symm).2 hfj.symm
      | exact h.2 hfi.symm hfj.symm
      | exact (h.1 hfj.symm).1 hfi.symm
      | exact (h.1 hfj.symm).2 hfi.symm
      | exact h.2 hfj.symm hfi.symm
theorem isInducedPath4 {G : SimpleGraph V} {v1 v2 v3 v4 : V} (h12 : G.Adj v1 v2)
    (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n24 : ¬ G.Adj v2 v4) : IsInducedPath G [v1, v2, v3, v4] := by
  have d12 := h12.ne
  have d23 := h23.ne
  have d34 := h34.ne
  have d13 : v1 ≠ v3 := fun e => n14 (e ▸ h34)
  have d14 : v1 ≠ v4 := fun e => n13 (e ▸ h34.symm)
  have d24 : v2 ≠ v4 := fun e => n14 (e ▸ h12)
  have n31 : ¬ G.Adj v3 v1 := fun h => n13 h.symm
  have n41 : ¬ G.Adj v4 v1 := fun h => n14 h.symm
  have n42 : ¬ G.Adj v4 v2 := fun h => n24 h.symm
  refine ⟨by simp, by simp [d12, d13, d14, d23, d24, d34], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [h12, h23, h34, n13, n14, n24, h12.symm, h23.symm, h34.symm, n31, n41, n42]
theorem ep24 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F7 G) (v1 v2 v3 v4 : V)
    (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4) (n13 : ¬ G.Adj v1 v3)
    (n14 : ¬ G.Adj v1 v4) (n24 : ¬ G.Adj v2 v4) (X Y : Finset V) (hXY : Disjoint X Y)
    (hX : Conn G X) (hY : AC G Y) (h1X' : v1 ∉ X) (h2X' : v2 ∉ X) (h3X' : v3 ∉ X)
    (h4X' : v4 ∉ X) (h1Y' : v1 ∉ Y) (h2Y' : v2 ∉ Y) (h3Y' : v3 ∉ Y) (h4Y' : v4 ∉ Y)
    (h2Y : ∀ y ∈ Y, G.Adj v2 y) (h3Y : ∀ y ∈ Y, G.Adj v3 y)
    (h2X : ∀ x ∈ X, ¬ G.Adj v2 x) (h3X : ∀ x ∈ X, ¬ G.Adj v3 x)
    (h1Y : ¬ ∀ y ∈ Y, G.Adj v1 y) (h4Y : ¬ ∀ y ∈ Y, G.Adj v4 y)
    (h1X : ∃ x ∈ X, G.Adj v1 x) (h4X : ∃ x ∈ X, G.Adj v4 x) :
    ∃ y ∈ Y, ∀ x ∈ X, ¬ G.Adj y x := by
  have d12 := h12.ne
  have d34 := h34.ne
  have d14 : v1 ≠ v4 := fun e => n13 (e ▸ h34.symm)
  have d24 : v2 ≠ v4 := fun e => n14 (e ▸ h12)
  have d13 : v1 ≠ v3 := fun e => n14 (e ▸ h34)
  obtain ⟨x1, hx1, h1x1⟩ := h1X
  obtain ⟨x4, hx4, h4x4⟩ := h4X
  set F : Finset V := insert v1 (insert v4 X) with hFdef
  have hF4 : Conn G (insert v4 X) := hX.insert v4 x4 hx4 h4x4
  have hF : Conn G F := hF4.insert v1 x1 (Finset.mem_insert_of_mem hx1) h1x1
  have hF1 : Conn G (insert v1 X) := hX.insert v1 x1 hx1 h1x1
  have e1 : ((F : Set V) \ {v1}) = ((insert v4 X : Finset V) : Set V) := by
    ext w; simp only [hFdef, Finset.coe_insert, Set.mem_diff, Set.mem_insert_iff,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hne⟩
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Or.inr (Or.inl h), fun e => d14 (e ▸ h)⟩
      · exact ⟨Or.inr (Or.inr h), fun e => h1X' (e ▸ h)⟩
  have e4 : ((F : Set V) \ {v4}) = ((insert v1 X : Finset V) : Set V) := by
    ext w; simp only [hFdef, Finset.coe_insert, Set.mem_diff, Set.mem_insert_iff,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hne⟩
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Or.inl h, fun e => d14 (h ▸ e)⟩
      · exact ⟨Or.inr (Or.inr h), fun e => h4X' (e ▸ h)⟩
  have hFY : Disjoint (F : Set V) (Y : Set V) := by
    rw [Set.disjoint_left]
    intro w hw hwY
    simp only [hFdef, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw
    rcases hw with rfl | rfl | hw
    · exact h1Y' hwY
    · exact h4Y' hwY
    · exact Finset.disjoint_left.mp hXY hw hwY
  have hmemF : ∀ w, w ∈ (F : Set V) ↔ w = v1 ∨ w = v4 ∨ w ∈ X := by
    intro w; simp [hFdef]
  rcases crst_17_2 G hG (F : Set V) (Y : Set V) hFY (isConnectedSet_of_conn hF)
    (isConnectedSet_of_conn (conn_of_AC hY)) v2 v3 v1 v4
    ⟨by rw [hmemF]; rintro (h | h | h); exacts [d12 h.symm, d24 h, h2X' h], by simpa using h2Y'⟩
    ⟨by rw [hmemF]; rintro (h | h | h); exacts [d13 h.symm, d34 h, h3X' h], by simpa using h3Y'⟩
    (by rw [hmemF]; exact Or.inl rfl) (by rw [hmemF]; exact Or.inr (Or.inl rfl))
    (isInducedPath4 h12 h23 h34 n13 n14 n24)
    (fun y hy => h2Y y (by simpa using hy)) (fun y hy => h3Y y (by simpa using hy))
    (fun h => h1Y (fun y hy => h y (by simpa using hy)))
    (fun h => h4Y (fun y hy => h y (by simpa using hy)))
    (by
      intro f hf; rw [hmemF] at hf
      rcases hf with rfl | rfl | hf
      · exact iff_of_true h12.symm rfl
      · exact iff_of_false n24 d14.symm
      · simp only [h2X f hf, false_iff]; rintro rfl; exact h1X' hf)
    (by
      intro f hf; rw [hmemF] at hf
      rcases hf with rfl | rfl | hf
      · exact iff_of_false (fun h => n13 h.symm) d14
      · exact iff_of_true h34 rfl
      · simp only [h3X f hf, false_iff]; rintro rfl; exact h4X' hf)
    (by rw [e1]; exact isConnectedSet_of_conn hF4)
    (by rw [e4]; exact isConnectedSet_of_conn hF1) with
    ⟨y, hy, hyF⟩ | ⟨y1, hy1, y2, hy2, -, hy1F, -⟩
  · exact ⟨y, by simpa using hy, fun x hx => hyF x (by rw [hmemF]; exact Or.inr (Or.inr hx))⟩
  · refine ⟨y1, by simpa using hy1, fun x hx hadj => ?_⟩
    have := (hy1F x (by rw [hmemF]; exact Or.inr (Or.inr hx))).mp hadj
    exact h1X' (this ▸ hx)
theorem oddWheel_of_IHole {G : SimpleGraph V} {c : ℕ → V} {m : ℕ} (hc : IHole G c m)
    (hm : 6 ≤ m) {Y : Finset V} (hY : AC G Y) (hdisj : ∀ i, i < m → c i ∉ Y) (i j : ℕ)
    (hij : i + 1 < j) (hjm : j + 1 < m) (hci : ∀ y ∈ Y, G.Adj (c i) y)
    (hci1 : ∀ y ∈ Y, G.Adj (c (i + 1)) y) (hcj : ∀ y ∈ Y, G.Adj (c j) y)
    (hcj1 : ∀ y ∈ Y, G.Adj (c (j + 1)) y) (s k : ℕ) (hk : Odd k) (hskm : s + k + 1 < m)
    (hseg : ∀ t, t ≤ k → ∀ y ∈ Y, G.Adj (c (s + t)) y)
    (hL : ¬ ∀ y ∈ Y, G.Adj (c ((s + m - 1) % m)) y)
    (hR : ¬ ∀ y ∈ Y, G.Adj (c (s + k + 1)) y) : ContainsOddWheel G := by
  have hm0 : 0 < m := by omega
  have hlen : ((List.range m).map c).length = m := by simp
  have hcyc := cyc_range_map c m
  refine ⟨(List.range m).map c, (Y : Set V), isHole_of_IHole hc, by rw [hlen]; exact hm,
    by simpa using hY.1, isConnectedSet_of_conn (conn_of_AC hY), ?_, ?_, ?_⟩
  · intro v hv hvY
    obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hv
    exact hdisj t ht (by simpa using hvY)
  · refine ⟨i, j, by rw [hlen]; omega, by rw [hlen]; omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hlen, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hlen, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · intro t ht v hv y hy
      rw [hcyc i t hm0, Option.some.injEq] at hv
      subst hv
      interval_cases t
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hci y (by simpa using hy)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hci1 y (by simpa using hy)
    · intro t ht v hv y hy
      rw [hcyc j t hm0, Option.some.injEq] at hv
      subst hv
      interval_cases t
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hcj y (by simpa using hy)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hcj1 y (by simpa using hy)
  · refine ⟨s, k, by rw [hlen]; omega, hk, by rw [hlen]; omega, ?_, ?_, ?_⟩
    · intro t ht v hv y hy
      rw [hcyc s t hm0, Option.some.injEq] at hv
      subst hv
      rw [Nat.mod_eq_of_lt (by omega)]; exact hseg t ht y (by simpa using hy)
    · intro v hv hcomp
      rw [hlen, hcyc s (m - 1) hm0, Option.some.injEq] at hv
      subst hv
      apply hL
      intro y hy
      have := hcomp y (by simpa using hy)
      rwa [show s + (m - 1) = s + m - 1 by omega] at this
    · intro v hv hcomp
      rw [hcyc s (k + 1) hm0, Option.some.injEq] at hv
      subst hv
      apply hR
      intro y hy
      have := hcomp y (by simpa using hy)
      rwa [Nat.mod_eq_of_lt (by omega), ← Nat.add_assoc] at this
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V W : Type*}
def complEmb {G' : SimpleGraph W} {G : SimpleGraph V} (f : G' ↪g G) : G'ᶜ ↪g Gᶜ where
  toFun := f
  inj' := f.injective
  map_rel_iff' := by
    intro a b
    simp only [Function.Embedding.coeFn_mk, SimpleGraph.compl_adj, f.map_adj_iff, ne_eq,
      f.injective.eq_iff]
section emb
variable {G' : SimpleGraph W} {G : SimpleGraph V} (f : G' ↪g G)
include f
theorem isHole_map {l : List W} (h : IsHole G' l) : IsHole G (l.map f) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, hnd.map f.injective, fun i j => ?_⟩
  have hi := i.2
  have hj := j.2
  simp only [List.length_map] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_map, f.map_adj_iff]
  exact hadj ⟨i, hi⟩ ⟨j, hj⟩
theorem isInducedPath_map {l : List W} (h : IsInducedPath G' l) : IsInducedPath G (l.map f) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, hnd.map f.injective, fun i j => ?_⟩
  have hi := i.2
  have hj := j.2
  simp only [List.length_map] at hi hj ⊢
  simp only [List.get_eq_getElem, List.getElem_map, f.map_adj_iff]
  exact hadj ⟨i, hi⟩ ⟨j, hj⟩
theorem isBerge_of_emb (h : IsBerge G) : IsBerge G' := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · simpa using h.1 _ (isHole_map f hl)
  · simpa using h.2 _ (isHole_map (complEmb f) hl)
theorem appearsK4_of_emb (h : AppearsK4 G') : AppearsK4 G := by
  obtain ⟨n, H, br, R, h1, h2, ⟨e⟩⟩ := h
  exact ⟨n, H, br, R, h1, h2, ⟨e.trans f⟩⟩
theorem mem_map_emb {l : List W} {x : V} : x ∈ l.map f ↔ ∃ y ∈ l, f y = x := by
  simp [List.mem_map]
theorem head_map_emb {l : List W} {y : W} : (l.map f).head? = some (f y) ↔ l.head? = some y := by
  rw [List.head?_map]
  cases l.head? <;> simp [f.injective.eq_iff]
theorem last_map_emb {l : List W} {y : W} :
    (l.map f).getLast? = some (f y) ↔ l.getLast? = some y := by
  rw [List.getLast?_map]
  cases l.getLast? <;> simp [f.injective.eq_iff]
theorem longPrism_of_emb (h : ContainsLongPrism G') : ContainsLongPrism G := by
  obtain ⟨P, ⟨hP1, hP2, hP3⟩, i, hi⟩ := h
  refine ⟨fun i => (P i).map f, ⟨fun i => ⟨isInducedPath_map f (hP1 i).1, by
    simpa using (hP1 i).2⟩, ?_, ?_⟩, i, by simpa using hi⟩
  · intro i j hij x hx hx'
    obtain ⟨y, hy, rfl⟩ := (mem_map_emb f).mp hx
    obtain ⟨y', hy', hyy⟩ := (mem_map_emb f).mp hx'
    rw [f.injective.eq_iff] at hyy
    exact hP2 i j hij y hy (hyy ▸ hy')
  · intro i j hij x hx z hz
    obtain ⟨y, hy, rfl⟩ := (mem_map_emb f).mp hx
    obtain ⟨y', hy', rfl⟩ := (mem_map_emb f).mp hz
    rw [f.map_adj_iff, head_map_emb, head_map_emb, last_map_emb, last_map_emb]
    exact hP3 i j hij y hy y' hy'
theorem dd_of_emb (h : ContainsDoubleDiamond G') : ContainsDoubleDiamond G := by
  obtain ⟨g, hg, hadj⟩ := h
  exact ⟨f ∘ g, f.injective.comp hg, fun x y => by simp [f.map_adj_iff, hadj]⟩
theorem cyc_map (l : List W) (i t : ℕ) : cyc (l.map f) i t = (cyc l i t).map f := by
  unfold cyc
  simp [List.getElem?_map]
theorem isConnectedSet_map {Y : Set W} (h : IsConnectedSet G' Y) :
    IsConnectedSet G (f '' Y) := by
  intro u hu v hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  let g : G'.induce Y →g G.induce (f '' Y) :=
    ⟨fun x => ⟨f x.1, Set.mem_image_of_mem f x.2⟩, fun {x y} hxy => by
      show G.Adj (f x.1) (f y.1)
      rw [f.map_adj_iff]; exact hxy⟩
  exact (h u' hu' v' hv').map g
theorem isComplete_map {v : W} {Y : Set W} :
    IsCompleteTo G (f v) (f '' Y) ↔ IsCompleteTo G' v Y := by
  constructor
  · intro h y hy
    have := h (f y) (Set.mem_image_of_mem f hy)
    rwa [f.map_adj_iff] at this
  · rintro h _ ⟨y, hy, rfl⟩
    rw [f.map_adj_iff]; exact h y hy
theorem oddWheel_of_emb (h : ContainsOddWheel G') : ContainsOddWheel G := by
  obtain ⟨cl, Y, hH, h6, hne, hconn, hdisj, ⟨i, j, hi, hj, a1, a2, a3, a4, hci, hcj⟩,
    ⟨s, k, hs, hk, hk2, hseg, hL, hR⟩⟩ := h
  have hlen : (cl.map f).length = cl.length := by simp
  refine ⟨cl.map f, f '' Y, isHole_map f hH, by rw [hlen]; exact h6, hne.image f,
    isConnectedSet_map (complEmb f) hconn, ?_, ⟨i, j, ?_⟩, ⟨s, k, ?_⟩⟩
  · intro v hv hvY
    obtain ⟨y, hy, rfl⟩ := (mem_map_emb f).mp hv
    obtain ⟨y', hy', hyy⟩ := hvY
    rw [f.injective.eq_iff] at hyy
    subst hyy
    exact hdisj _ hy hy'
  · rw [hlen]
    refine ⟨hi, hj, a1, a2, a3, a4, fun t ht v hv => ?_, fun t ht v hv => ?_⟩
    · rw [cyc_map] at hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact (isComplete_map f).mpr (hci t ht w hw)
    · rw [cyc_map] at hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact (isComplete_map f).mpr (hcj t ht w hw)
  · rw [hlen]
    refine ⟨hs, hk, hk2, fun t ht v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [cyc_map] at hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact (isComplete_map f).mpr (hseg t ht w hw)
    · rw [← hlen, cyc_map] at hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [isComplete_map f]
      exact hL w (by simpa using hw)
    · rw [cyc_map] at hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [isComplete_map f]
      exact hR w hw
end emb
theorem F7.of_emb {G' : SimpleGraph W} {G : SimpleGraph V} (f : G' ↪g G) (h : F7 G) : F7 G' := by
  obtain ⟨⟨⟨⟨hB, hK, hKc⟩, hL, hLc⟩, hD⟩, hO, hOc⟩ := h
  exact ⟨⟨⟨⟨isBerge_of_emb f hB, fun h => hK (appearsK4_of_emb f h),
    fun h => hKc (appearsK4_of_emb (complEmb f) h)⟩, fun h => hL (longPrism_of_emb f h),
    fun h => hLc (longPrism_of_emb (complEmb f) h)⟩, fun h => hD (dd_of_emb f h)⟩,
    fun h => hO (oddWheel_of_emb f h), fun h => hOc (oddWheel_of_emb (complEmb f) h)⟩
theorem F7.induce {G : SimpleGraph V} (S : Set V) (h : F7 G) : F7 (G.induce S) :=
  F7.of_emb (SimpleGraph.Embedding.induce S) h
theorem F7.induce_compl {G : SimpleGraph V} (S : Set V) (h : F7 Gᶜ) : F7 (G.induce S)ᶜ :=
  F7.of_emb (complEmb (SimpleGraph.Embedding.induce S)) h
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V]
structure Ctx (G : SimpleGraph V) (T : Finset V) : Prop where
  k : K157 V
  f7 : F7 G
  f7c : F7 Gᶜ
  ac : AC G T
  nc : ∃ x y, XC G T x ∧ XC G T y ∧ x ≠ y ∧ ¬ G.Adj x y
  cl : ∀ v, v ∉ T → ¬ XC G T v → ∀ x y, XC G T x → XC G T y → G.Adj v x → G.Adj v y → x ≠ y →
    G.Adj x y
def Outer (G : SimpleGraph V) (T : Finset V) (p : ℕ → V) (k : ℕ) : Prop :=
  IP G p k ∧ 2 ≤ k ∧ XC G T (p 0) ∧ XC G T (p k) ∧
    ∀ t, 0 < t → t < k → p t ∉ T ∧ ¬ XC G T (p t)
namespace Ctx
variable {G : SimpleGraph V} {T : Finset V}
theorem berge (h : Ctx G T) : IsBerge G := F7.berge h.f7
theorem bergec (h : Ctx G T) : IsBerge Gᶜ := F7.berge h.f7c
theorem adjT (h : Ctx G T) {x t : V} (hx : XC G T x) (ht : t ∈ T) : G.Adj x t := hx.2 t ht
theorem ne_of_T (h : Ctx G T) {x t : V} (hx : XC G T x) (ht : t ∈ T) : x ≠ t :=
  fun e => hx.1 (e ▸ ht)
theorem nonnbr (h : Ctx G T) {v : V} (hv : v ∉ T) (hvN : ¬ XC G T v) :
    ∃ t ∈ T, ¬ G.Adj v t ∧ v ≠ t := by
  by_contra hno
  push Not at hno
  exact hvN ⟨hv, fun t ht => by
    by_contra hh
    exact hv ((hno t ht hh) ▸ ht)⟩
theorem nonnbr_c (h : Ctx G T) {v : V} (hv : v ∉ T) (hvN : ¬ XC G T v) :
    ∃ t ∈ T, Gᶜ.Adj v t := by
  obtain ⟨t, ht, hn, hne⟩ := h.nonnbr hv hvN
  exact ⟨t, ht, (SimpleGraph.compl_adj G v t).mpr ⟨hne, hn⟩⟩
theorem outer3 (h : Ctx G T) {p : ℕ → V} {k : ℕ} (hp : Outer G T p k) : 3 ≤ k := by
  obtain ⟨hip, hk, h0, hk', hint⟩ := hp
  by_contra hlt
  have hk2 : k = 2 := by omega
  subst hk2
  have := h.cl (p 1) (hint 1 (by omega) (by omega)).1 (hint 1 (by omega) (by omega)).2 (p 0) (p 2)
    h0 hk' ((hip.adj 1 0 (by omega) (by omega)).mpr (by omega))
    ((hip.adj 1 2 (by omega) (by omega)).mpr (by omega))
    (fun e => by have := hip.inj 0 2 (by omega) (by omega) e; omega)
  exact absurd ((hip.adj 0 2 (by omega) (by omega)).mp this) (by omega)
theorem antipath (h : Ctx G T) {u w : V} (hu : u ∉ T) (huN : ¬ XC G T u) (hw : w ∉ T)
    (hwN : ¬ XC G T w) (huw : u ≠ w) (hadj : G.Adj u w) :
    ∃ ℓ s, IP Gᶜ s ℓ ∧ s 0 = u ∧ s ℓ = w ∧ 2 ≤ ℓ ∧ ∀ t, 0 < t → t < ℓ → s t ∈ T := by
  obtain ⟨t1, ht1, h1⟩ := h.nonnbr_c hu huN
  obtain ⟨t2, ht2, h2⟩ := h.nonnbr_c hw hwN
  exact path_through (conn_of_AC h.ac) hu hw huw (fun hc => hc.2 hadj) ht1 ht2 h1 h2
theorem outer_odd (h : Ctx G T) {p : ℕ → V} {k : ℕ} (hp : Outer G T p k) (hk : Odd k) :
    k = 3 ∧ ∀ v, XC G T v → G.Adj v (p 1) ∨ G.Adj v (p 2) := by
  have h3 := h.outer3 hp
  obtain ⟨hip, hk2, h0, hk', hint⟩ := hp
  have hpX : ∀ i, i ≤ k → p i ∉ T := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact h0.1
    by_cases hik : i = k
    · subst hik; exact hk'.1
    exact (hint i (by omega) (by omega)).1
  obtain ⟨e3, hv⟩ := rr21 h.berge (F7.noLP h.f7) h.ac hip hk h3 hpX h0 hk'
    (fun i h1 h2 => (hint i h1 h2).2)
  refine ⟨e3, fun v hv' => ?_⟩
  obtain ⟨t, ht1, ht2, hadj⟩ := hv v hv'
  subst e3
  interval_cases t
  · exact Or.inl hadj
  · exact Or.inr hadj
theorem lem33 (h : Ctx G T) {p : ℕ → V} {n : ℕ} (hp : IP G p n) (hn : 4 ≤ n) (h0 : XC G T (p 0))
    (hn' : XC G T (p n)) (h1 : ¬ XC G T (p 1)) (h2 : ¬ XC G T (p 2)) :
    (∀ ℓ s, IP Gᶜ s ℓ → s 0 = p 1 → s ℓ = p 2 → 2 ≤ ℓ → (∀ t, 0 < t → t < ℓ → s t ∈ T) →
      ℓ = 2) ∧ ∃ t ∈ T, ¬ G.Adj t (p 1) ∧ ¬ G.Adj t (p 2) := by
  have hadj : ∀ i j, i ≤ n → j ≤ n → (G.Adj (p i) (p j) ↔ (i + 1 = j ∨ j + 1 = i)) := hp.adj
  have hinj : ∀ i j, i ≤ n → j ≤ n → p i = p j → i = j := hp.inj
  have hpT : ∀ j, j ≤ n → p j ∉ T := by
    intro j hj hT
    by_cases hj0 : j = 0
    · subst hj0; exact h0.1 hT
    by_cases hjn : j = n
    · subst hjn; exact hn'.1 hT
    by_cases hj1 : j = 1
    · subst hj1
      have := (hadj n 1 le_rfl (by omega)).mp (h.adjT hn' hT); omega
    · have := (hadj 0 j (by omega) hj).mp (h.adjT h0 hT); omega
  have key : ∀ ℓ s, IP Gᶜ s ℓ → s 0 = p 1 → s ℓ = p 2 → 2 ≤ ℓ →
      (∀ t, 0 < t → t < ℓ → s t ∈ T) → ℓ = 2 := by
    intro ℓ s hs hs0 hsl hl hsT
    have hsv : ∀ t, t ≤ ℓ → s t = p 1 ∨ s t = p 2 ∨ s t ∈ T := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inl hs0
      by_cases htl : t = ℓ
      · subst htl; exact Or.inr (Or.inl hsl)
      exact Or.inr (Or.inr (hsT t (by omega) (by omega)))
    have hcn : ∀ j, j ≤ n → 3 ≤ j → ∀ t, t ≤ ℓ → s t ≠ p j := by
      intro j hj hj3 t ht e
      rcases hsv t ht with h' | h' | h'
      · have := hinj 1 j (by omega) hj (h'.symm.trans e); omega
      · have := hinj 2 j (by omega) hj (h'.symm.trans e); omega
      · exact hpT j hj (e ▸ h')
    have hc0 : ∀ t, t ≤ ℓ → s t ≠ p 0 := by
      intro t ht e
      rcases hsv t ht with h' | h' | h'
      · have := hinj 1 0 (by omega) (by omega) (h'.symm.trans e); omega
      · have := hinj 2 0 (by omega) (by omega) (h'.symm.trans e); omega
      · exact hpT 0 (by omega) (e ▸ h')
    have hev : Even ℓ := by
      refine apex_even h.bergec.1 hs hl (p n) (fun t ht e => hcn n le_rfl (by omega) t ht e.symm)
        ?_ ?_ ?_
      · rw [hs0, SimpleGraph.compl_adj]
        refine ⟨fun e => by have := hinj n 1 le_rfl (by omega) e; omega, fun hh => ?_⟩
        have := (hadj n 1 le_rfl (by omega)).mp hh; omega
      · rw [hsl, SimpleGraph.compl_adj]
        refine ⟨fun e => by have := hinj n 2 le_rfl (by omega) e; omega, fun hh => ?_⟩
        have := (hadj n 2 le_rfl (by omega)).mp hh; omega
      · intro t h1 h2 hh
        exact hh.2 (h.adjT hn' (hsT t h1 h2))
    have hq : IP Gᶜ (app s ℓ (fun _ => p 0)) (ℓ + 0 + 1) := by
      refine IP.append hs (IP.single Gᶜ (p 0)) (fun i j hi hj e => hc0 i hi e) ?_
      intro i j hi hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [SimpleGraph.compl_adj]
      constructor
      · rintro ⟨-, hn0⟩
        by_contra hne
        rcases hsv i hi with h' | h' | h'
        · rw [h'] at hn0; exact hn0 ((hadj 1 0 (by omega) (by omega)).mpr (by omega))
        · have hi2 : i = ℓ := by
            by_contra hil
            have := hs.inj i ℓ hi le_rfl (h'.trans hsl.symm); omega
          exact hne ⟨hi2, trivial⟩
        · exact hn0 (h.adjT h0 h').symm
      · rintro ⟨rfl, -⟩
        rw [hsl]
        exact ⟨fun e => by have := hinj 2 0 (by omega) (by omega) e; omega,
          fun hh => by have := (hadj 2 0 (by omega) (by omega)).mp hh; omega⟩
    set X : Finset V := (Finset.Icc 3 n).image p with hX
    have hXmem : ∀ x, x ∈ X ↔ ∃ j, 3 ≤ j ∧ j ≤ n ∧ p j = x := by
      intro x; simp [hX, Finset.mem_Icc, and_assoc]
    have hXac : AC Gᶜ X := by
      refine AC_of_conn ⟨p n, (hXmem _).mpr ⟨n, by omega, le_rfl, rfl⟩⟩ ?_
      rw [compl_compl]
      exact Conn.ip hp le_rfl
    have hqX : ∀ i, i ≤ ℓ + 0 + 1 → app s ℓ (fun _ => p 0) i ∉ X := by
      intro i hi hiX
      obtain ⟨j, hj3, hjn, hj⟩ := (hXmem _).mp hiX
      by_cases hil : i ≤ ℓ
      · rw [app_le hil] at hj; exact hcn j hjn hj3 i hil hj.symm
      · rw [app_gt (by omega)] at hj
        have := hinj j 0 hjn (by omega) hj; omega
    have hXc : ∀ v, (∀ j, 3 ≤ j → j ≤ n → v ≠ p j ∧ ¬ G.Adj v (p j)) → v ∉ X → XC Gᶜ X v := by
      intro v hv hvX
      refine ⟨hvX, fun x hx => ?_⟩
      obtain ⟨j, hj3, hjn, rfl⟩ := (hXmem x).mp hx
      exact (SimpleGraph.compl_adj G _ _).mpr (hv j hj3 hjn)
    have hodd : Odd (ℓ + 0 + 1) := by
      obtain ⟨r, hr⟩ := hev; exact ⟨r, by omega⟩
    obtain ⟨e3, -⟩ := rr21 h.bergec h.f7.1.1.2.2 hXac hq hodd (by omega) hqX
      (by
        rw [app_le (Nat.zero_le _), hs0]
        refine hXc _ (fun j hj3 hjn => ⟨fun e => ?_, fun hh => ?_⟩) (hqX 0 (by omega) ∘ ?_)
        · have := hinj 1 j (by omega) hjn e; omega
        · have := (hadj 1 j (by omega) hjn).mp hh; omega
        · intro hh; rwa [app_le (Nat.zero_le _), hs0])
      (by
        rw [app_gt (by omega)]
        refine hXc _ (fun j hj3 hjn => ⟨fun e => ?_, fun hh => ?_⟩) ?_
        · have := hinj 0 j (by omega) hjn e; omega
        · have := (hadj 0 j (by omega) hjn).mp hh; omega
        · have := hqX (ℓ + 0 + 1) le_rfl; rwa [app_gt (by omega)] at this)
      (by
        intro i hi1 hi2 hxc
        by_cases hil : i < ℓ
        · rw [app_le (by omega)] at hxc
          have hT := hsT i hi1 hil
          have hpn : p n ∈ X := (hXmem _).mpr ⟨n, by omega, le_rfl, rfl⟩
          exact (hxc.2 _ hpn).2 (h.adjT hn' hT).symm
        · have hil' : i = ℓ := by omega
          subst hil'
          rw [app_le le_rfl, hsl] at hxc
          have hp3 : p 3 ∈ X := (hXmem _).mpr ⟨3, le_rfl, by omega, rfl⟩
          exact (hxc.2 _ hp3).2 ((hadj 2 3 (by omega) (by omega)).mpr (by omega)))
    omega
  refine ⟨key, ?_⟩
  have hp12 : G.Adj (p 1) (p 2) := (hadj 1 2 (by omega) (by omega)).mpr (by omega)
  obtain ⟨ℓ, s, hs, hs0, hsl, hl, hsT⟩ := h.antipath (hpT 1 (by omega)) h1 (hpT 2 (by omega)) h2
    hp12.ne hp12
  have e2 := key ℓ s hs hs0 hsl hl hsT
  subst e2
  refine ⟨s 1, hsT 1 (by omega) (by omega), fun hh => ?_, fun hh => ?_⟩
  · have := (hs.adj 0 1 (by omega) (by omega)).mpr (by omega)
    rw [hs0] at this
    exact this.2 hh.symm
  · have := (hs.adj 1 2 (by omega) (by omega)).mpr (by omega)
    rw [hsl] at this
    exact this.2 hh
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Ctx
variable {G : SimpleGraph V} {T : Finset V}
theorem case31 (h : Ctx G T) (hno : ∀ p k, ¬ Outer G T p k) (v0 : V) (hv0 : v0 ∉ T)
    (hv0N : ¬ XC G T v0) : AdmitsStarCutset G := by
  classical
  set K : Finset V := T ∪ Finset.univ.filter (fun v => XC G T v) with hK
  have hmemK : ∀ v, v ∈ K ↔ v ∈ T ∨ XC G T v := by intro v; simp [hK]
  have hv0K : v0 ∉ K := by rw [hmemK]; tauto
  set F := comp G Kᶜ v0 with hF
  have hFK : ∀ f ∈ F, f ∉ T ∧ ¬ XC G T f := by
    intro f hf
    have h1 : f ∉ K := by simpa using comp_sub hf
    rw [hmemK] at h1
    tauto
  have hcl : ∀ x y, XC G T x → XC G T y → x ≠ y → (∃ f ∈ F, G.Adj x f) →
      (∃ f ∈ F, G.Adj y f) → G.Adj x y := by
    rintro x y hx hy hxy ⟨f, hf, hxf⟩ ⟨g, hg, hyg⟩
    by_contra hn
    obtain ⟨ℓ, q, hq, hq0, hql, hl, hqF⟩ := path_through comp_conn
      (fun hx' => (hFK x hx').2 hx) (fun hy' => (hFK y hy').2 hy) hxy hn hf hg hxf hyg
    exact hno q ℓ ⟨hq, hl, hq0 ▸ hx, hql ▸ hy, fun t h1 h2 => hFK _ (hqF t h1 h2)⟩
  obtain ⟨x1, x2, hx1, hx2, hx12, hn12⟩ := h.nc
  by_cases hA : ∃ y, XC G T y ∧ ∃ f ∈ F, G.Adj y f
  · obtain ⟨y, hy, hyF⟩ := hA
    have hz : ∃ z, XC G T z ∧ z ≠ y ∧ ∀ f ∈ F, ¬ G.Adj z f := by
      by_cases h1 : ∃ f ∈ F, G.Adj x1 f
      · by_cases h2 : ∃ f ∈ F, G.Adj x2 f
        · exact absurd (hcl x1 x2 hx1 hx2 hx12 h1 h2) hn12
        · push Not at h2
          exact ⟨x2, hx2, fun e => by
            obtain ⟨f, hf, hyf⟩ := hyF; exact h2 f hf (e ▸ hyf), h2⟩
      · push Not at h1
        exact ⟨x1, hx1, fun e => by
          obtain ⟨f, hf, hyf⟩ := hyF; exact h1 f hf (e ▸ hyf), h1⟩
    obtain ⟨z, hz, hzy, hzF⟩ := hz
    refine star_of_comp K v0 hv0K y z ((hmemK y).mpr (Or.inr hy)) ((hmemK z).mpr (Or.inr hz))
      hzy hzF ?_
    intro x hx hxy hxF
    rcases (hmemK x).mp hx with hxT | hxN
    · exact h.adjT hy hxT
    · exact hcl y x hy hxN (Ne.symm hxy) hyF hxF
  · push Not at hA
    refine star_of_comp K v0 hv0K x1 x2 ((hmemK x1).mpr (Or.inr hx1))
      ((hmemK x2).mpr (Or.inr hx2)) (Ne.symm hx12) (hA x2 hx2) ?_
    intro x hx hxy hxF
    rcases (hmemK x).mp hx with hxT | hxN
    · exact h.adjT hx1 hxT
    · obtain ⟨f, hf, hxf⟩ := hxF
      exact absurd hxf (hA x hxN f hf)
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def f3 (x y z : V) : ℕ → V := fun t => if t = 0 then x else if t = 1 then y else z
def f4 (w x y z : V) : ℕ → V :=
  fun t => if t = 0 then w else if t = 1 then x else if t = 2 then y else z
@[simp] theorem f3_0 (x y z : V) : f3 x y z 0 = x := rfl
@[simp] theorem f3_1 (x y z : V) : f3 x y z 1 = y := rfl
@[simp] theorem f3_2 (x y z : V) : f3 x y z 2 = z := rfl
@[simp] theorem f4_0 (w x y z : V) : f4 w x y z 0 = w := rfl
@[simp] theorem f4_1 (w x y z : V) : f4 w x y z 1 = x := rfl
@[simp] theorem f4_2 (w x y z : V) : f4 w x y z 2 = y := rfl
@[simp] theorem f4_3 (w x y z : V) : f4 w x y z 3 = z := rfl
theorem IP3 {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (nxz : ¬ G.Adj x z) (dxz : x ≠ z) : IP G (f3 x y z) 2 := by
  have d1 := hxy.ne
  have d2 := hyz.ne
  have n1 : ¬ G.Adj z x := fun h => nxz h.symm
  refine ⟨fun i j hi hj e => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all
  · interval_cases i <;> interval_cases j <;> simp_all [hxy.symm, hyz.symm]
theorem IP4 {G : SimpleGraph V} {w x y z : V} (hwx : G.Adj w x) (hxy : G.Adj x y)
    (hyz : G.Adj y z) (nwy : ¬ G.Adj w y) (nwz : ¬ G.Adj w z) (nxz : ¬ G.Adj x z) :
    IP G (f4 w x y z) 3 := by
  have d1 := hwx.ne
  have d2 := hxy.ne
  have d3 := hyz.ne
  have d4 : w ≠ y := fun e => nwz (e ▸ hyz)
  have d5 : w ≠ z := fun e => nwy (e ▸ hyz.symm)
  have d6 : x ≠ z := fun e => nwz (e ▸ hwx)
  have n1 : ¬ G.Adj y w := fun h => nwy h.symm
  have n2 : ¬ G.Adj z w := fun h => nwz h.symm
  have n3 : ¬ G.Adj z x := fun h => nxz h.symm
  refine ⟨fun i j hi hj e => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all
  · interval_cases i <;> interval_cases j <;> simp_all [hwx.symm, hxy.symm, hyz.symm]
def img [DecidableEq V] (p : ℕ → V) (n : ℕ) : Finset V := (Finset.range (n + 1)).image p
theorem mem_img [DecidableEq V] {p : ℕ → V} {n : ℕ} {x : V} :
    x ∈ img p n ↔ ∃ t, t ≤ n ∧ p t = x := by
  simp only [img, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
theorem img_rev [DecidableEq V] (p : ℕ → V) (n : ℕ) : img (fun t => p (n - t)) n = img p n := by
  ext x
  simp only [mem_img]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨n - t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨n - t, by omega, by rw [Nat.sub_sub_self ht]⟩
theorem card_lt_of [DecidableEq V] {A B : Finset V} (hsub : ∀ x ∈ A, x ∈ B) (w : V) (hw : w ∈ B)
    (hwA : w ∉ A) : A.card < B.card :=
  Finset.card_lt_card ⟨hsub, fun h => hwA (h hw)⟩
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
theorem Outer.rev {p : ℕ → V} {k : ℕ} (hp : Outer G T p k) :
    Outer G T (fun t => p (k - t)) k := by
  obtain ⟨hip, hk, h0, hk', hint⟩ := hp
  refine ⟨hip.rev, hk, by simpa using hk', by simpa using h0, fun t h1 h2 => ?_⟩
  exact hint (k - t) (by omega) (by omega)
theorem Outer.ends {p : ℕ → V} {k : ℕ} (hp : Outer G T p k) (t : ℕ) (ht : t ≤ k) : p t ∉ T := by
  obtain ⟨hip, hk, h0, hk', hint⟩ := hp
  by_cases h0' : t = 0
  · subst h0'; exact h0.1
  by_cases hk'' : t = k
  · subst hk''; exact hk'.1
  exact (hint t (by omega) (by omega)).1
theorem outer4 {w x y z : V} (hwx : G.Adj w x) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (nwy : ¬ G.Adj w y) (nwz : ¬ G.Adj w z) (nxz : ¬ G.Adj x z) (hw : XC G T w) (hz : XC G T z)
    (hx : x ∉ T) (hxN : ¬ XC G T x) (hy : y ∉ T) (hyN : ¬ XC G T y) :
    Outer G T (f4 w x y z) 3 := by
  refine ⟨IP4 hwx hxy hyz nwy nwz nxz, by omega, by simpa using hw, by simpa using hz,
    fun t h1 h2 => ?_⟩
  interval_cases t
  · exact ⟨hx, hxN⟩
  · exact ⟨hy, hyN⟩
def Zs (G : SimpleGraph V) (T : Finset V) (v : V) : Prop :=
  XC G T v ∧ ∃ u, XC G T u ∧ u ≠ v ∧ ¬ G.Adj u v
namespace Ctx
theorem claim1 (h : Ctx G T) {q : ℕ → V} {k : ℕ} (hq : Outer G T q k) (hk : Odd k) :
    k = 3 ∧ ∀ v, Zs G T v → (G.Adj v (q 1) ↔ ¬ G.Adj v (q 2)) := by
  obtain ⟨e3, hv⟩ := h.outer_odd hq hk
  subst e3
  refine ⟨rfl, fun v ⟨hvN, u, huN, huv, hnuv⟩ => ?_⟩
  obtain ⟨hip, -, -, -, hint⟩ := hq
  have h1 := hint 1 (by omega) (by omega)
  have h2 := hint 2 (by omega) (by omega)
  have key : ∀ i, 0 < i → i < 3 → G.Adj v (q i) → ¬ G.Adj u (q i) := by
    intro i hi1 hi2 hvi hui
    have hi := hint i hi1 hi2
    exact hnuv (h.cl (q i) hi.1 hi.2 u v huN hvN hui.symm hvi.symm huv)
  constructor
  · intro hv1 hv2
    rcases hv u huN with hu | hu
    · exact key 1 (by omega) (by omega) hv1 hu
    · exact key 2 (by omega) (by omega) hv2 hu
  · intro hn
    rcases hv v hvN with h' | h'
    · exact h'
    · exact absurd h' hn
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
structure Cfg (G : SimpleGraph V) (T : Finset V) (p : ℕ → V) (n : ℕ) (a b : V) : Prop where
  P : Outer G T p n
  ev : Even n
  aT : a ∉ T
  aN : ¬ XC G T a
  bT : b ∉ T
  bN : ¬ XC G T b
  ab : G.Adj a b
  pa : G.Adj (p 0) a
  pb : ¬ G.Adj (p 0) b
  bn : G.Adj b (p n)
  an : ¬ G.Adj a (p n)
def IHm (G : SimpleGraph V) (T : Finset V) (m : ℕ) : Prop :=
  ∀ p n q k, Outer G T p n → Even n → Outer G T q k → Odd k → (img p n ∪ img q k).card < m →
    False
namespace Cfg
variable {p : ℕ → V} {n : ℕ} {a b : V}
theorem ip (c : Cfg G T p n a b) : IP G p n := c.P.1
theorem p0N (c : Cfg G T p n a b) : XC G T (p 0) := c.P.2.2.1
theorem pnN (c : Cfg G T p n a b) : XC G T (p n) := c.P.2.2.2.1
theorem int (c : Cfg G T p n a b) (t : ℕ) (h1 : 0 < t) (h2 : t < n) :
    p t ∉ T ∧ ¬ XC G T (p t) := c.P.2.2.2.2 t h1 h2
theorem rev (c : Cfg G T p n a b) : Cfg G T (fun t => p (n - t)) n b a := by
  refine ⟨c.P.rev, c.ev, c.bT, c.bN, c.aT, c.aN, c.ab.symm, ?_, ?_, ?_, ?_⟩
  · simpa using c.bn.symm
  · simpa using fun h => c.an h.symm
  · simpa using c.pa.symm
  · simpa using fun h => c.pb h.symm
theorem Q (c : Cfg G T p n a b) (h : Ctx G T) : Outer G T (f4 (p 0) a b (p n)) 3 := by
  have h3 := h.outer3 c.P
  refine outer4 c.pa c.ab c.bn c.pb ?_ c.an c.p0N c.pnN c.aT c.aN c.bT c.bN
  intro hh
  have := (c.ip.adj 0 n (by omega) le_rfl).mp hh
  omega
theorem n4 (c : Cfg G T p n a b) (h : Ctx G T) : 4 ≤ n := by
  have h3 := h.outer3 c.P
  obtain ⟨r, hr⟩ := c.ev
  omega
theorem img_Q (c : Cfg G T p n a b) {x : V} (hx : x ∈ img (f4 (p 0) a b (p n)) 3) :
    x = p 0 ∨ x = a ∨ x = b ∨ x = p n := by
  obtain ⟨t, ht, rfl⟩ := mem_img.mp hx
  interval_cases t <;> simp
theorem a_ne_N (c : Cfg G T p n a b) {x : V} (hx : XC G T x) : a ≠ x := fun e => c.aN (e ▸ hx)
theorem b_ne_N (c : Cfg G T p n a b) {x : V} (hx : XC G T x) : b ≠ x := fun e => c.bN (e ▸ hx)
end Cfg
namespace Ctx
variable {p : ℕ → V} {n : ℕ} {a b : V}
theorem only_first (h : Ctx G T) (c : Cfg G T p n a b) (hIH : IHm G T (img p n ∪ {a, b}).card)
    (haP : ∀ t, t ≤ n → p t ≠ a) (hbP : ∀ t, t ≤ n → p t ≠ b) :
    ∀ t, 1 < t → t ≤ n → ¬ G.Adj a (p t) := by
  intro t0 ht0 ht0n hat0
  have hn4 := c.n4 h
  obtain ⟨i, hi1, hin, hai, himax⟩ := exists_max (P := fun t => G.Adj a (p t)) (i := t0) (j := n)
    ⟨t0, le_rfl, ht0n, hat0⟩
  have hin' : i < n := by
    rcases Nat.lt_or_ge i n with h' | h'
    · exact h'
    · exact absurd (show i = n by omega ▸ hai) c.an
  have hR : IP G (app (pair2 (p 0) a) 1 (fun t => p (i + t))) (1 + (n - i) + 1) := by
    refine IP.append (pair2_IP c.pa) (c.ip.sub i n (by omega) le_rfl) ?_ ?_
    · intro s u hs hu
      interval_cases s
      · simp only [pair2_zero]
        intro e; have := c.ip.inj 0 (i + u) (by omega) (by omega) e; omega
      · simp only [pair2_one]
        exact fun e => haP (i + u) (by omega) e.symm
    · intro s u hs hu
      interval_cases s
      · simp only [pair2_zero]
        rw [c.ip.adj 0 (i + u) (by omega) (by omega)]; omega
      · simp only [pair2_one]
        constructor
        · intro hh
          by_contra hu0
          have hu : u ≠ 0 := fun e => hu0 ⟨trivial, e⟩
          exact himax (i + u) (by omega) (by omega) hh
        · rintro ⟨-, rfl⟩; simpa using hai
  have hRv : ∀ t, t ≤ 1 + (n - i) + 1 → app (pair2 (p 0) a) 1 (fun t => p (i + t)) t =
      if t = 0 then p 0 else if t = 1 then a else p (i + (t - 2)) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [app_le]
    by_cases h1 : t = 1
    · subst h1; simp [app_le]
    rw [app_gt (by omega)]; simp only [h0, h1, if_false]
    congr 1
  have hRout : Outer G T (app (pair2 (p 0) a) 1 (fun t => p (i + t))) (1 + (n - i) + 1) := by
    refine ⟨hR, by omega, ?_, ?_, ?_⟩
    · rw [hRv 0 (by omega)]; simpa using c.p0N
    · rw [hRv _ le_rfl]; simp only [show 1 + (n - i) + 1 ≠ 0 by omega,
        show 1 + (n - i) + 1 ≠ 1 by omega, if_false]
      rw [show i + (1 + (n - i) + 1 - 2) = n by omega]; exact c.pnN
    · intro t h1 h2
      rw [hRv t h2.le]
      by_cases h1' : t = 1
      · subst h1'; simp [c.aT, c.aN]
      · simp only [show t ≠ 0 by omega, h1', if_false]
        exact c.int _ (by omega) (by omega)
  have himgR : ∀ x ∈ img (app (pair2 (p 0) a) 1 (fun t => p (i + t))) (1 + (n - i) + 1),
      x = a ∨ ∃ t, t ≤ n ∧ p t = x ∧ t ≠ 1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_img.mp hx
    rw [hRv t ht]
    by_cases h0 : t = 0
    · subst h0; exact Or.inr ⟨0, by omega, by simp, by omega⟩
    by_cases h1 : t = 1
    · subst h1; simp
    · simp only [h0, h1, if_false]; exact Or.inr ⟨i + (t - 2), by omega, rfl, by omega⟩
  have hp1 : p 1 ∈ img p n ∪ {a, b} :=
    Finset.mem_union_left _ (mem_img.mpr ⟨1, by omega, rfl⟩)
  rcases Nat.even_or_odd (1 + (n - i) + 1) with hev | hodd
  · refine hIH _ _ _ _ hRout hev (c.Q h) (by decide) (card_lt_of ?_ (p 1) hp1 ?_)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases himgR x hx with rfl | ⟨t, ht, rfl, -⟩
        · simp
        · exact Finset.mem_union_left _ (mem_img.mpr ⟨t, ht, rfl⟩)
      · rcases c.img_Q hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (mem_img.mpr ⟨0, by omega, rfl⟩)
        · simp
        · simp
        · exact Finset.mem_union_left _ (mem_img.mpr ⟨n, le_rfl, rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases himgR _ hx with e | ⟨t, ht, e, ht1⟩
        · exact haP 1 (by omega) e
        · exact ht1 (c.ip.inj t 1 ht (by omega) e)
      · rcases c.img_Q hx with e | e | e | e
        · have := c.ip.inj 1 0 (by omega) (by omega) e; omega
        · exact haP 1 (by omega) e
        · exact hbP 1 (by omega) e
        · have := c.ip.inj 1 n (by omega) le_rfl e; omega
  · refine hIH _ _ _ _ c.P c.ev hRout hodd (card_lt_of ?_ b (by simp) ?_)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · rcases himgR x hx with rfl | ⟨t, ht, rfl, -⟩
        · simp
        · exact Finset.mem_union_left _ (mem_img.mpr ⟨t, ht, rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨t, ht, e⟩ := mem_img.mp hx; exact hbP t ht e
      · rcases himgR _ hx with e | ⟨t, ht, e, -⟩
        · exact c.ab.ne e.symm
        · exact hbP t ht e
theorem caseA1 (h : Ctx G T) (c : Cfg G T p n a b) (haP : ∀ t, t ≤ n → p t ≠ a)
    (hbP : ∀ t, t ≤ n → p t ≠ b) (ha1 : ∀ t, 1 < t → t ≤ n → ¬ G.Adj a (p t))
    (hap1 : G.Adj a (p 1)) (hb : ∀ t, 0 < t → t < n → ¬ G.Adj b (p t)) : False := by
  have hn4 := c.n4 h
  have hp := c.ip
  have h1 := c.int 1 (by omega) (by omega)
  have h2 := c.int 2 (by omega) (by omega)
  obtain ⟨ℓ, s, hs, hs0, hsl, hl, hsT⟩ := h.antipath c.aT c.aN h1.1 h1.2
    (fun e => haP 1 (by omega) e.symm) hap1
  have hD := IHole.apex hs hl (p n) ?_ ?_ ?_ ?_
  rotate_left
  · intro t ht e
    by_cases h0 : t = 0
    · subst h0; rw [hs0] at e; exact haP n le_rfl e
    by_cases hl' : t = ℓ
    · subst hl'; rw [hsl] at e; have := hp.inj n 1 le_rfl (by omega) e; omega
    · exact c.pnN.1 (e ▸ hsT t (by omega) (by omega))
  · rw [hs0, SimpleGraph.compl_adj]; exact ⟨fun e => haP n le_rfl e, fun hh => c.an hh.symm⟩
  · rw [hsl, SimpleGraph.compl_adj]
    exact ⟨fun e => by have := hp.inj n 1 le_rfl (by omega) e; omega,
      fun hh => by have := (hp.adj n 1 le_rfl (by omega)).mp hh; omega⟩
  · intro t h1' h2' hh; exact hh.2 (h.adjT c.pnN (hsT t h1' h2'))
  have hpath : IP G (app (fun _ => a) 0 (fun t => p (1 + t))) (0 + (n - 1) + 1) := by
    refine IP.append (IP.single G a) (hp.sub 1 n (by omega) le_rfl) ?_ ?_
    · intro i j hi hj e; exact haP (1 + j) (by omega) e.symm
    · intro i j hi hj
      have hi0 : i = 0 := by omega
      subst hi0
      simp only
      constructor
      · intro hh; by_contra hj0
        have hj : j ≠ 0 := fun e => hj0 ⟨trivial, e⟩
        exact ha1 (1 + j) (by omega) (by omega) hh
      · rintro ⟨-, rfl⟩; simpa using hap1
  have hval : ∀ t, t ≤ 0 + (n - 1) + 1 → app (fun _ => a) 0 (fun t => p (1 + t)) t =
      if t = 0 then a else p t := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [app_le]
    · rw [app_gt (by omega)]; simp only [h0, if_false]; congr 1; omega
  have hC := IHole.apex hpath (by omega) b ?_ ?_ ?_ ?_
  rotate_left
  · intro t ht e
    rw [hval t ht] at e
    by_cases h0 : t = 0
    · simp only [h0, if_true] at e; exact c.ab.ne e.symm
    · simp only [h0, if_false] at e; exact hbP t (by omega) e.symm
  · rw [hval 0 (by omega)]; simpa using c.ab.symm
  · rw [hval _ le_rfl]; simp only [show 0 + (n - 1) + 1 ≠ 0 by omega, if_false]
    rw [show 0 + (n - 1) + 1 = n by omega]; exact c.bn
  · intro t h1' h2'
    rw [hval t h2'.le]; simp only [show t ≠ 0 by omega, if_false]
    exact hb t h1' (by omega)
  have hl2 : ℓ = 2 := by
    by_contra hne
    refine no_hole_antihole3 h.k h.f7.1 hC (by omega) hD (by omega) a (p 1) (p n)
      (fun e => haP 1 (by omega) e.symm) (fun e => haP n le_rfl e.symm)
      (fun e => by have := hp.inj 1 n (by omega) le_rfl e; omega) ?_ ?_ ?_
    · refine ⟨⟨0, by omega, by rw [app_le (by omega), hval 0 (by omega)]; simp⟩,
        ⟨0, by omega, by rw [app_le (by omega), hs0]⟩⟩
    · refine ⟨⟨1, by omega, by rw [app_le (by omega), hval 1 (by omega)]; simp⟩,
        ⟨ℓ, by omega, by rw [app_le le_rfl, hsl]⟩⟩
    · refine ⟨⟨0 + (n - 1) + 1, by omega, by rw [app_le le_rfl, hval _ le_rfl]; simp only [
          show 0 + (n - 1) + 1 ≠ 0 by omega, if_false]; congr 1; omega⟩,
        ⟨ℓ + 1, by omega, app_last s ℓ (p n)⟩⟩
  subst hl2
  have ht := hsT 1 (by omega) (by omega)
  have hat : ¬ G.Adj a (s 1) := by
    have := (hs.adj 0 1 (by omega) (by omega)).mpr (by omega)
    rw [hs0] at this; exact this.2
  have htp1 : ¬ G.Adj (s 1) (p 1) := by
    have := (hs.adj 1 2 (by omega) (by omega)).mpr (by omega)
    rw [hsl] at this; exact this.2
  set t := s 1 with htdef
  set F : Finset V := insert b (insert t ((Finset.Icc 2 n).image p)) with hF
  have hFmem : ∀ w, w ∈ F ↔ w = b ∨ w = t ∨ ∃ j, 2 ≤ j ∧ j ≤ n ∧ p j = w := by
    intro w; simp [hF, Finset.mem_Icc, and_assoc, eq_comm]
  have hFc : Conn G F := by
    have hP2 : p n ∈ (Finset.Icc 2 n).image p :=
      Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    have h1' := (Conn.ip (i := 2) hp le_rfl).insert t (p n) hP2 (h.adjT c.pnN ht).symm
    exact h1'.insert b (p n) (Finset.mem_insert_of_mem hP2) c.bn
  have hnb2 : ¬ G.Adj (p 2) b := fun hh => hb 2 (by omega) (by omega) hh.symm
  refine no_catch3 h.f7 (p 1) a (p 0) hap1.symm
    ((hp.adj 1 0 (by omega) (by omega)).mpr (by omega)) c.pa.symm F hFc ?_ ?_ ?_
    ⟨p 2, (hFmem _).mpr (Or.inr (Or.inr ⟨2, le_rfl, by omega, rfl⟩)),
      (hp.adj 1 2 (by omega) (by omega)).mpr (by omega)⟩
    ⟨b, (hFmem _).mpr (Or.inl rfl), c.ab⟩
    ⟨t, (hFmem _).mpr (Or.inr (Or.inl rfl)), h.adjT c.p0N ht⟩ ?_ (p 2) b ?_ ?_ hnb2
  · rw [hFmem]; rintro (e | e | ⟨j, hj2, hjn, e⟩)
    · exact hbP 1 (by omega) e
    · exact h1.1 (e ▸ ht)
    · have := hp.inj j 1 hjn (by omega) e; omega
  · rw [hFmem]; rintro (e | e | ⟨j, hj2, hjn, e⟩)
    · exact c.ab.ne e
    · exact c.aT (e ▸ ht)
    · exact haP j hjn e
  · rw [hFmem]; rintro (e | e | ⟨j, hj2, hjn, e⟩)
    · exact c.bN (e ▸ c.p0N)
    · exact c.p0N.1 (e ▸ ht)
    · have := hp.inj j 0 hjn (by omega) e; omega
  · intro w hw
    rw [hFmem] at hw
    rcases hw with rfl | rfl | ⟨j, hj2, hjn, rfl⟩
    · exact ⟨fun hh => absurd hh.symm (hb 1 (by omega) (by omega)), fun _ => c.pb⟩
    · exact ⟨fun hh => absurd hh.symm htp1, fun hh => absurd hh hat⟩
    · refine ⟨fun hh => ?_, fun hh => absurd hh (ha1 j (by omega) hjn)⟩
      have := (hp.adj 1 j (by omega) hjn).mp hh
      refine ⟨ha1 j (by omega) hjn, fun hh' => ?_⟩
      have := (hp.adj 0 j (by omega) hjn).mp hh'; omega
  · intro w hw hh
    rw [hFmem] at hw
    rcases hw with rfl | rfl | ⟨j, hj2, hjn, rfl⟩
    · exact absurd hh.symm (hb 1 (by omega) (by omega))
    · exact absurd hh.symm htp1
    · have := (hp.adj 1 j (by omega) hjn).mp hh
      rw [show j = 2 by omega]
  · intro w hw hh
    rw [hFmem] at hw
    rcases hw with rfl | rfl | ⟨j, hj2, hjn, rfl⟩
    · rfl
    · exact absurd hh hat
    · exact absurd hh (ha1 j (by omega) hjn)
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace Ctx
variable {p : ℕ → V} {n : ℕ} {a b : V}
theorem caseA (h : Ctx G T) (c : Cfg G T p n a b) (hIH : IHm G T (img p n ∪ {a, b}).card)
    (haP : ∀ t, t ≤ n → p t ≠ a) (hbP : ∀ t, t ≤ n → p t ≠ b) : False := by
  have hn4 := c.n4 h
  have hp := c.ip
  have hIH' : IHm G T (img (fun t => p (n - t)) n ∪ {b, a}).card := by
    rw [img_rev, Finset.pair_comm]; exact hIH
  have haP' : ∀ t, t ≤ n → (fun t => p (n - t)) t ≠ b := fun t ht => hbP (n - t) (by omega)
  have hbP' : ∀ t, t ≤ n → (fun t => p (n - t)) t ≠ a := fun t ht => haP (n - t) (by omega)
  by_cases ha : ∃ t, 0 < t ∧ t < n ∧ G.Adj a (p t)
  · have ha1 := h.only_first c hIH haP hbP
    have hap1 : G.Adj a (p 1) := by
      obtain ⟨t, h1, h2, hat⟩ := ha
      by_cases ht1 : t = 1
      · subst ht1; exact hat
      · exact absurd hat (ha1 t (by omega) (by omega))
    by_cases hb : ∃ t, 0 < t ∧ t < n ∧ G.Adj b (p t)
    · have hb1 := h.only_first c.rev hIH' haP' hbP'
      have hbn1 : G.Adj b (p (n - 1)) := by
        obtain ⟨t, h1, h2, hbt⟩ := hb
        by_cases ht1 : t = n - 1
        · subst ht1; exact hbt
        · have := hb1 (n - t) (by omega) (by omega)
          rw [Nat.sub_sub_self (by omega)] at this
          exact absurd hbt this
      have hH := hole_of_append (hp.sub 1 (n - 1) (by omega) (by omega)) (pair2_IP c.ab.symm)
        ?_ ?_ (by omega)
      · have := hH.even h.berge.1
        obtain ⟨r, hr⟩ := c.ev
        obtain ⟨r', hr'⟩ := this
        omega
      · intro i j hi hj e
        interval_cases j
        · exact hbP _ (by omega) e
        · exact haP _ (by omega) e
      · intro i j hi hj
        interval_cases j
        · rw [pair2_zero]
          constructor
          · intro hh
            have hi' : i = n - 1 - 1 := by
              by_contra hne
              have := hb1 (n - (1 + i)) (by omega) (by omega)
              rw [Nat.sub_sub_self (by omega)] at this
              exact this hh.symm
            exact Or.inl ⟨hi', rfl⟩
          · rintro (⟨hi', -⟩ | ⟨-, h'⟩)
            · rw [show 1 + i = n - 1 by omega]; exact hbn1.symm
            · exact absurd h' (by decide)
        · rw [pair2_one]
          constructor
          · intro hh
            have hi' : i = 0 := by
              by_contra hne
              exact ha1 (1 + i) (by omega) (by omega) hh.symm
            exact Or.inr ⟨hi', rfl⟩
          · rintro (⟨-, h'⟩ | ⟨rfl, -⟩)
            · exact absurd h' (by decide)
            · simpa using hap1.symm
    · push Not at hb
      exact h.caseA1 c haP hbP ha1 hap1 hb
  · push Not at ha
    by_cases hb : ∃ t, 0 < t ∧ t < n ∧ G.Adj b (p t)
    · have hb1 := h.only_first c.rev hIH' haP' hbP'
      have hbn1 : G.Adj b ((fun t => p (n - t)) 1) := by
        obtain ⟨t, h1, h2, hbt⟩ := hb
        by_cases ht1 : t = n - 1
        · subst ht1; exact hbt
        · have := hb1 (n - t) (by omega) (by omega)
          rw [Nat.sub_sub_self (by omega)] at this
          exact absurd hbt this
      refine h.caseA1 c.rev haP' hbP' hb1 hbn1 ?_
      intro t h1 h2
      exact ha (n - t) (by omega) (by omega)
    · push Not at hb
      have hH := hole_of_append hp (pair2_IP c.ab.symm) ?_ ?_ (by omega)
      · have := hH.even h.berge.1
        obtain ⟨r, hr⟩ := c.ev
        obtain ⟨r', hr'⟩ := this
        omega
      · intro i j hi hj e
        interval_cases j
        · exact hbP _ hi e
        · exact haP _ hi e
      · intro i j hi hj
        interval_cases j
        · rw [pair2_zero]
          constructor
          · intro hh
            have hin : i = n := by
              by_contra hne
              by_cases hi0 : i = 0
              · subst hi0; exact c.pb hh
              · exact hb i (by omega) (by omega) hh.symm
            exact Or.inl ⟨hin, rfl⟩
          · rintro (⟨rfl, -⟩ | ⟨-, h'⟩)
            · exact c.bn.symm
            · exact absurd h' (by decide)
        · rw [pair2_one]
          constructor
          · intro hh
            have hi0 : i = 0 := by
              by_contra hne
              by_cases hin : i = n
              · subst hin; exact c.an hh.symm
              · exact ha i (by omega) (by omega) hh.symm
            exact Or.inr ⟨hi0, rfl⟩
          · rintro (⟨-, h'⟩ | ⟨rfl, -⟩)
            · exact absurd h' (by decide)
            · exact c.pa
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace Ctx
variable {p : ℕ → V} {n : ℕ} {b : V}
theorem holeC (h : Ctx G T) (c : Cfg G T p n (p 1) b) {t : V} (ht : t ∈ T)
    (ht1 : ¬ G.Adj t (p 1)) (ht2 : ¬ G.Adj t (p 2)) :
    ∃ i cC, 3 ≤ i ∧ i ≤ n ∧ IHole G cC (i + 2) ∧ (∀ u, u ≤ i → cC u = p u) ∧ cC (i + 1) = t := by
  have hn4 := c.n4 h
  have hp := c.ip
  obtain ⟨i, hi1, hin, hti, himin⟩ := exists_min (P := fun u => G.Adj t (p u)) (i := 1) (j := n)
    ⟨n, by omega, le_rfl, (h.adjT c.pnN ht).symm⟩
  have hi3 : 3 ≤ i := by
    by_contra hlt
    interval_cases i
    · exact ht1 hti
    · exact ht2 hti
  have hsub := hp.sub 0 i (by omega) hin
  simp only [Nat.zero_add, Nat.sub_zero] at hsub
  refine ⟨i, app (fun u => p u) i (fun _ => t), hi3, hin, IHole.apex hsub (by omega) t ?_ ?_ ?_ ?_,
    fun u hu => app_le hu, app_last _ _ _⟩
  · intro u hu e; exact c.P.ends u (by omega) (e ▸ ht)
  · exact (h.adjT c.p0N ht).symm
  · exact hti
  · intro u h1 h2; exact himin u (by omega) h2
theorem holeD (h : Ctx G T) (c : Cfg G T p n (p 1) b) (hbP : ∀ t, t ≤ n → p t ≠ b) {ℓ : ℕ}
    {s : ℕ → V} (hs : IP Gᶜ s ℓ) (hs0 : s 0 = p 1) (hsl : s ℓ = b) (hl : 2 ≤ ℓ)
    (hsT : ∀ t, 0 < t → t < ℓ → s t ∈ T) :
    IHole Gᶜ (app s ℓ (pair2 (p 0) (p n))) (ℓ + 1 + 2) := by
  have hn4 := c.n4 h
  have hp := c.ip
  have hp0n : Gᶜ.Adj (p 0) (p n) := by
    refine (SimpleGraph.compl_adj G _ _).mpr ⟨fun e => ?_, fun hh => ?_⟩
    · have := hp.inj 0 n (by omega) le_rfl e; omega
    · have := (hp.adj 0 n (by omega) le_rfl).mp hh; omega
  refine hole_of_append hs (pair2_IP hp0n) ?_ ?_ (by omega)
  · intro i j hi hj e
    interval_cases j
    · rw [pair2_zero] at e
      by_cases h0 : i = 0
      · subst h0; rw [hs0] at e; have := hp.inj 1 0 (by omega) (by omega) e; omega
      by_cases hl' : i = ℓ
      · subst hl'; rw [hsl] at e; exact hbP 0 (by omega) e.symm
      · exact c.p0N.1 (e ▸ hsT i (by omega) (by omega))
    · rw [pair2_one] at e
      by_cases h0 : i = 0
      · subst h0; rw [hs0] at e; have := hp.inj 1 n (by omega) le_rfl e; omega
      by_cases hl' : i = ℓ
      · subst hl'; rw [hsl] at e; exact hbP n le_rfl e.symm
      · exact c.pnN.1 (e ▸ hsT i (by omega) (by omega))
  · intro i j hi hj
    interval_cases j
    · rw [pair2_zero, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hne, hn⟩
        have hil : i = ℓ := by
          by_contra hne'
          by_cases h0 : i = 0
          · subst h0; rw [hs0] at hn; exact hn ((hp.adj 1 0 (by omega) (by omega)).mpr (by omega))
          · exact hn (h.adjT c.p0N (hsT i (by omega) (by omega))).symm
        exact Or.inl ⟨hil, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨-, h'⟩)
        · rw [hsl]; exact ⟨fun e => hbP 0 (by omega) e.symm, fun hh => c.pb hh.symm⟩
        · exact absurd h' (by decide)
    · rw [pair2_one, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hne, hn⟩
        have hi0 : i = 0 := by
          by_contra hne'
          by_cases hl' : i = ℓ
          · subst hl'; rw [hsl] at hn; exact hn c.bn
          · exact hn (h.adjT c.pnN (hsT i (by omega) (by omega))).symm
        exact Or.inr ⟨hi0, rfl⟩
      · rintro (⟨-, h'⟩ | ⟨rfl, -⟩)
        · exact absurd h' (by decide)
        · rw [hs0]
          exact ⟨fun e => by have := hp.inj 1 n (by omega) le_rfl e; omega,
            fun hh => by have := (hp.adj 1 n (by omega) le_rfl).mp hh; omega⟩
theorem p2_complete (h : Ctx G T) (c : Cfg G T p n (p 1) b) (hbP : ∀ t, t ≤ n → p t ≠ b)
    {ℓ : ℕ} {s : ℕ → V} (hs : IP Gᶜ s ℓ) (hs0 : s 0 = p 1) (hsl : s ℓ = b) (hl : 2 ≤ ℓ)
    (hsT : ∀ t, 0 < t → t < ℓ → s t ∈ T) : ∀ m, 0 < m → m < ℓ → G.Adj (p 2) (s m) := by
  have hn4 := c.n4 h
  have hp := c.ip
  have h1 := c.int 1 (by omega) (by omega)
  have h2 := c.int 2 (by omega) (by omega)
  obtain ⟨h33, -⟩ := h.lem33 hp hn4 c.p0N c.pnN h1.2 h2.2
  intro m0 hm0 hm0l
  by_contra hn0
  obtain ⟨j, hj1, hjl, hjn, hjmin⟩ := exists_min (P := fun m => ¬ G.Adj (p 2) (s m)) (i := 1)
    (j := ℓ - 1) ⟨m0, by omega, by omega, hn0⟩
  have hsub := hs.sub 0 j (by omega) (by omega)
  simp only [Nat.zero_add, Nat.sub_zero] at hsub
  have hS' : IP Gᶜ (app (fun u => s u) j (fun _ => p 2)) (j + 0 + 1) := by
    refine IP.append hsub (IP.single Gᶜ (p 2)) ?_ ?_
    · intro i k hi hk e
      by_cases h0 : i = 0
      · subst h0; rw [hs0] at e; have := hp.inj 1 2 (by omega) (by omega) e; omega
      · exact h2.1 (e ▸ hsT i (by omega) (by omega))
    · intro i k hi hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hne, hn⟩
        have hij : i = j := by
          by_contra hne'
          by_cases h0 : i = 0
          · subst h0; rw [hs0] at hn; exact hn ((hp.adj 1 2 (by omega) (by omega)).mpr (by omega))
          · exact hjmin i (by omega) (by omega) (fun hh => hn hh.symm)
        exact ⟨hij, trivial⟩
      · rintro ⟨rfl, -⟩
        exact ⟨fun e => h2.1 (e ▸ hsT i (by omega) (by omega)), fun hh => hjn hh.symm⟩
  have hj1' : j = 1 := by
    have := h33 (j + 0 + 1) _ hS' (by rw [app_le (by omega)]; exact hs0)
      (by rw [app_gt (by omega)]) (by omega)
      (fun u hu1 hu2 => by rw [app_le (by omega)]; exact hsT u hu1 (by omega))
    omega
  subst hj1'
  have ht := hsT 1 (by omega) (by omega)
  have ht1 : ¬ G.Adj (s 1) (p 1) := by
    have := (hs.adj 0 1 (by omega) (by omega)).mpr (by omega)
    rw [hs0] at this; exact fun hh => this.2 hh.symm
  obtain ⟨i, cC, hi3, hin, hC, hCv, hCt⟩ := h.holeC c ht ht1 (fun hh => hjn hh.symm)
  have hD := h.holeD c hbP hs hs0 hsl hl hsT
  refine no_hole_antihole3 h.k h.f7.1 hC (by omega) hD (by omega) (p 0) (p 1) (s 1)
    (fun e => by have := hp.inj 0 1 (by omega) (by omega) e; omega)
    (fun e => c.p0N.1 (e ▸ ht)) (fun e => h1.1 (e ▸ ht)) ?_ ?_ ?_
  · exact ⟨⟨0, by omega, hCv 0 (by omega)⟩, ⟨ℓ + 1, by omega, by rw [app_gt (by omega)]; simp⟩⟩
  · exact ⟨⟨1, by omega, hCv 1 (by omega)⟩, ⟨0, by omega, by rw [app_le (by omega)]; exact hs0⟩⟩
  · exact ⟨⟨i + 1, by omega, hCt⟩, ⟨1, by omega, app_le (by omega)⟩⟩
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace Ctx
variable {p : ℕ → V} {n : ℕ} {b : V}
theorem caseB (h : Ctx G T) (c : Cfg G T p n (p 1) b) (hbP : ∀ t, t ≤ n → p t ≠ b) : False := by
  have hn4 := c.n4 h
  have hp := c.ip
  have h1 := c.int 1 (by omega) (by omega)
  have h2 := c.int 2 (by omega) (by omega)
  have hp12 : G.Adj (p 1) (p 2) := (hp.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have hp02 : ¬ G.Adj (p 0) (p 2) := fun hh => by
    have := (hp.adj 0 2 (by omega) (by omega)).mp hh; omega
  obtain ⟨-, t, htT, htp1, htp2⟩ := h.lem33 hp hn4 c.p0N c.pnN h1.2 h2.2
  obtain ⟨ℓ, s, hs, hs0, hsl, hl, hsT⟩ := h.antipath h1.1 h1.2 c.bT c.bN
    (fun e => hbP 1 (by omega) e) c.ab
  have hD := h.holeD c hbP hs hs0 hsl hl hsT
  have hlodd : Odd ℓ := by
    obtain ⟨r, hr⟩ := hD.even h.bergec.1
    exact ⟨r - 2, by omega⟩
  have hl3 : 3 ≤ ℓ := by obtain ⟨r, hr⟩ := hlodd; omega
  have hcomp := h.p2_complete c hbP hs hs0 hsl hl hsT
  obtain ⟨i, cC, hi3, hin, hC, hCv, hCt⟩ := h.holeC c htT htp1 htp2
  have hsv : ∀ m, m ≤ ℓ → s m = p 1 ∨ s m = b ∨ (s m ∈ T ∧ 0 < m ∧ m < ℓ) := by
    intro m hm
    by_cases h0 : m = 0
    · subst h0; exact Or.inl hs0
    by_cases hl' : m = ℓ
    · subst hl'; exact Or.inr (Or.inl hsl)
    exact Or.inr (Or.inr ⟨hsT m (by omega) (by omega), by omega, by omega⟩)
  have htS : ∀ m, m ≤ ℓ → s m ≠ t := by
    intro m hm e
    rcases hsv m hm with h' | h' | ⟨h', hm1, hm2⟩
    · exact h1.1 (h'.symm.trans e ▸ htT)
    · exact c.bT (h'.symm.trans e ▸ htT)
    · exact htp2 (e ▸ (hcomp m hm1 hm2).symm)
  have hbp2 : b ≠ p 2 := fun e => hbP 2 (by omega) e.symm
  have hsb : ∀ m, m < ℓ → s m ≠ b := fun m hm e => by
    have := hs.inj m ℓ hm.le le_rfl (e.trans hsl.symm); omega
  have hTne : ∀ m, 0 < m → m < ℓ → ∀ x, x ∉ T → s m ≠ x := fun m h1 h2 x hx e =>
    hx (e ▸ hsT m h1 h2)
  have hsadjb : ∀ m, m < ℓ → (Gᶜ.Adj (s m) b ↔ m + 1 = ℓ) := by
    intro m hm
    rw [← hsl, hs.adj m ℓ hm.le le_rfl]; omega
  have htadj : ∀ m, 2 ≤ m → m ≤ ℓ → G.Adj t (s m) := by
    intro m0 hm0 hm0l
    by_contra hn0
    obtain ⟨j, hj2, hjl, hjn, hjmax⟩ := exists_max (P := fun m => ¬ G.Adj t (s m)) (i := 2)
      (j := ℓ) ⟨m0, hm0, hm0l, hn0⟩
    have hpt : Gᶜ.Adj (p 1) t := (SimpleGraph.compl_adj G _ _).mpr
      ⟨fun e => h1.1 (e ▸ htT), fun hh => htp1 hh.symm⟩
    have hS' : IP Gᶜ (app (pair2 (p 1) t) 1 (fun u => s (j + u))) (1 + (ℓ - j) + 1) := by
      refine IP.append (pair2_IP hpt) (hs.sub j ℓ (by omega) le_rfl) ?_ ?_
      · intro a u ha hu
        interval_cases a
        · rw [pair2_zero, ← hs0]; intro e; have := hs.inj 0 (j + u) (by omega) (by omega) e; omega
        · rw [pair2_one]; exact fun e => htS (j + u) (by omega) e.symm
      · intro a u ha hu
        interval_cases a
        · rw [pair2_zero, ← hs0, hs.adj 0 (j + u) (by omega) (by omega)]; omega
        · rw [pair2_one, SimpleGraph.compl_adj]
          constructor
          · rintro ⟨-, hn⟩
            have hu0 : u = 0 := by
              by_contra hne; exact hjmax (j + u) (by omega) (by omega) hn
            exact ⟨rfl, hu0⟩
          · rintro ⟨-, rfl⟩
            exact ⟨fun e => htS j hjl e.symm, hjn⟩
    have := h.p2_complete c hbP hS' (by rw [app_le (by omega)]; rfl)
      (by rw [app_gt (by omega)]; rw [← hsl]; show s (j + (1 + (ℓ - j) + 1 - 1 - 1)) = s ℓ; congr 1; omega) (by omega)
      (by
        intro u hu1 hu2
        by_cases hu : u = 1
        · subst hu; rw [app_le le_rfl]; exact htT
        · rw [app_gt (by omega)]; exact hsT _ (by omega) (by omega)) 1 (by omega) (by omega)
    rw [app_le le_rfl] at this
    exact htp2 this.symm
  have htb : G.Adj t b := hsl ▸ htadj ℓ (by omega) le_rfl
  have htp0 : G.Adj t (p 0) := (h.adjT c.p0N htT).symm
  have hbp0 : Gᶜ.Adj b (p 0) := (SimpleGraph.compl_adj G _ _).mpr
    ⟨fun e => hbP 0 (by omega) e.symm, fun hh => c.pb hh.symm⟩
  have hp2t : Gᶜ.Adj (p 2) t := (SimpleGraph.compl_adj G _ _).mpr
    ⟨fun e => h2.1 (e ▸ htT), fun hh => htp2 hh.symm⟩
  by_cases ht1 : G.Adj t (s 1)
  · 
    have htp1c : Gᶜ.Adj t (p 1) := (SimpleGraph.compl_adj G _ _).mpr
      ⟨fun e => h1.1 (e ▸ htT), htp1⟩
    have hf3 : IP Gᶜ (f3 (p 2) t (p 1)) 2 := IP3 hp2t htp1c (fun hh => hh.2 hp12.symm)
      (fun e => by have := hp.inj 2 1 (by omega) (by omega) e; omega)
    have hW : IP Gᶜ (app (f3 (p 2) t (p 1)) 2 (fun u => s (1 + u))) (2 + (ℓ - 1 - 1) + 1) := by
      refine IP.append hf3 (hs.sub 1 (ℓ - 1) (by omega) (by omega)) ?_ ?_
      · intro a u ha hu
        have hT' := hsT (1 + u) (by omega) (by omega)
        interval_cases a
        · exact fun e => h2.1 (by rw [show p 2 = s (1 + u) from e]; exact hT')
        · exact fun e => htS (1 + u) (by omega) e.symm
        · exact fun e => h1.1 (by rw [show p 1 = s (1 + u) from e]; exact hT')
      · intro a u ha hu
        interval_cases a
        · simp only [f3_0, SimpleGraph.compl_adj]
          refine iff_of_false (fun hh => hh.2 (hcomp (1 + u) (by omega) (by omega))) (by omega)
        · simp only [f3_1, SimpleGraph.compl_adj]
          refine iff_of_false (fun hh => hh.2 ?_) (by omega)
          by_cases hu0 : u = 0
          · subst hu0; simpa using ht1
          · exact htadj (1 + u) (by omega) (by omega)
        · simp only [f3_2]
          rw [← hs0, hs.adj 0 (1 + u) (by omega) (by omega)]; (first | omega | (simp <;> omega))
    have hWv : ∀ u, u ≤ 2 + (ℓ - 1 - 1) + 1 →
        app (f3 (p 2) t (p 1)) 2 (fun u => s (1 + u)) u =
          if u = 0 then p 2 else if u = 1 then t else if u = 2 then p 1 else s (u - 2) := by
      intro u hu
      by_cases hu2 : u ≤ 2
      · rw [app_le hu2]; interval_cases u <;> simp
      · rw [app_gt (by omega)]; simp only [show u ≠ 0 by omega, show u ≠ 1 by omega,
          show u ≠ 2 by omega, if_false]; congr 1; omega
    by_cases hp2b : G.Adj (p 2) b
    · have hH := hole_of_append hW (pair2_IP hbp0) ?_ ?_ (by omega)
      · obtain ⟨r, hr⟩ := hH.even h.bergec.1
        obtain ⟨r', hr'⟩ := hlodd
        omega
      · intro a j ha hj e
        rw [hWv a ha] at e
        interval_cases j
        · rw [pair2_zero] at e
          split_ifs at e with e0 e1 e2
          · exact hbp2 e.symm
          · exact c.bT (e ▸ htT)
          · exact hbP 1 (by omega) e
          · exact hsb (a - 2) (by omega) e
        · rw [pair2_one] at e
          split_ifs at e with e0 e1 e2
          · have := hp.inj 2 0 (by omega) (by omega) e; omega
          · exact c.p0N.1 (e ▸ htT)
          · have := hp.inj 1 0 (by omega) (by omega) e; omega
          · exact c.p0N.1 (e ▸ hsT (a - 2) (by omega) (by omega))
      · intro a j ha hj
        rw [hWv a ha]
        interval_cases j
        · rw [pair2_zero]
          split_ifs with e0 e1 e2
          · subst e0
            exact iff_of_false (fun hh => hh.2 hp2b) (by (first | omega | (simp <;> omega)))
          · subst e1
            exact iff_of_false (fun hh => hh.2 htb) (by omega)
          · subst e2
            exact iff_of_false (fun hh => hh.2 c.ab) (by omega)
          · rw [hsadjb (a - 2) (by omega)]; omega
        · rw [pair2_one]
          split_ifs with e0 e1 e2
          · subst e0
            exact iff_of_true ((SimpleGraph.compl_adj G _ _).mpr
              ⟨fun e => by have := hp.inj 2 0 (by omega) (by omega) e; omega,
                fun hh => hp02 hh.symm⟩) (Or.inr ⟨rfl, rfl⟩)
          · subst e1
            exact iff_of_false (fun hh => hh.2 htp0) (by omega)
          · subst e2
            exact iff_of_false (fun hh => hh.2 ((hp.adj 1 0 (by omega) (by omega)).mpr
              (by omega))) (by omega)
          · exact iff_of_false (fun hh => hh.2 (h.adjT c.p0N
              (hsT (a - 2) (by omega) (by omega))).symm) (by (first | omega | (simp <;> omega)))
    · have hb' := IHole.apex hW (by omega) b ?_ ?_ ?_ ?_
      · refine no_hole_antihole3 h.k h.f7.1 hC (by omega) hb' (by omega) (p 1) (p 2) t
          (fun e => by have := hp.inj 1 2 (by omega) (by omega) e; omega)
          (fun e => h1.1 (e ▸ htT)) (fun e => h2.1 (e ▸ htT)) ?_ ?_ ?_
        · exact ⟨⟨1, by omega, hCv 1 (by omega)⟩, ⟨2, by omega, by
            rw [app_le (by omega), hWv 2 (by omega)]; simp⟩⟩
        · exact ⟨⟨2, by omega, hCv 2 (by omega)⟩, ⟨0, by omega, by
            rw [app_le (by omega), hWv 0 (by omega)]; simp⟩⟩
        · exact ⟨⟨i + 1, by omega, hCt⟩, ⟨1, by omega, by
            rw [app_le (by omega), hWv 1 (by omega)]; simp⟩⟩
      · intro u hu e
        rw [hWv u hu] at e
        split_ifs at e with e0 e1 e2
        · exact hbp2 e
        · exact c.bT (e ▸ htT)
        · exact hbP 1 (by omega) e.symm
        · exact hsb (u - 2) (by omega) e.symm
      · rw [hWv 0 (by omega)]; simp only [if_true]
        exact (SimpleGraph.compl_adj G _ _).mpr ⟨hbp2, fun hh => hp2b hh.symm⟩
      · rw [hWv _ le_rfl]
        simp only [show 2 + (ℓ - 1 - 1) + 1 ≠ 0 by omega, show 2 + (ℓ - 1 - 1) + 1 ≠ 1 by omega,
          show 2 + (ℓ - 1 - 1) + 1 ≠ 2 by omega, if_false]
        rw [SimpleGraph.adj_comm, hsadjb _ (by omega)]; omega
      · intro u hu1 hu2
        rw [hWv u hu2.le]
        split_ifs with e0 e1 e2
        · omega
        · exact fun hh => hh.2 htb.symm
        · exact fun hh => hh.2 c.ab.symm
        · rw [SimpleGraph.adj_comm, hsadjb (u - 2) (by omega)]; omega
  · 
    have htc1 : Gᶜ.Adj t (s 1) := (SimpleGraph.compl_adj G _ _).mpr
      ⟨fun e => htS 1 (by omega) e.symm, ht1⟩
    have hU : IP Gᶜ (app (pair2 (p 2) t) 1 (fun u => s (1 + u))) (1 + (ℓ - 1 - 1) + 1) := by
      refine IP.append (pair2_IP hp2t) (hs.sub 1 (ℓ - 1) (by omega) (by omega)) ?_ ?_
      · intro a u ha hu
        have hT' := hsT (1 + u) (by omega) (by omega)
        interval_cases a
        · rw [pair2_zero]; exact fun e => h2.1 (e ▸ hT')
        · rw [pair2_one]; exact fun e => htS (1 + u) (by omega) e.symm
      · intro a u ha hu
        interval_cases a
        · rw [pair2_zero, SimpleGraph.compl_adj]
          exact iff_of_false (fun hh => hh.2 (hcomp (1 + u) (by omega) (by omega))) (by omega)
        · rw [pair2_one]
          by_cases hu0 : u = 0
          · subst hu0; exact iff_of_true (by simpa using htc1) ⟨rfl, rfl⟩
          · rw [SimpleGraph.compl_adj]
            exact iff_of_false (fun hh => hh.2 (htadj (1 + u) (by omega) (by omega))) (by omega)
    have hUv : ∀ u, u ≤ 1 + (ℓ - 1 - 1) + 1 →
        app (pair2 (p 2) t) 1 (fun u => s (1 + u)) u =
          if u = 0 then p 2 else if u = 1 then t else s (u - 1) := by
      intro u hu
      by_cases hu1 : u ≤ 1
      · rw [app_le hu1]; interval_cases u <;> simp
      · rw [app_gt (by omega)]; simp only [show u ≠ 0 by omega, show u ≠ 1 by omega, if_false]
        congr 1; omega
    by_cases hp2b : G.Adj (p 2) b
    · have hH := hole_of_append hU (pair2_IP hbp0) ?_ ?_ (by omega)
      · refine no_hole_antihole3 h.k h.f7.1 hC (by omega) hH (by omega) (p 0) (p 2) t
          (fun e => by have := hp.inj 0 2 (by omega) (by omega) e; omega)
          (fun e => c.p0N.1 (e ▸ htT)) (fun e => h2.1 (e ▸ htT)) ?_ ?_ ?_
        · exact ⟨⟨0, by omega, hCv 0 (by omega)⟩, ⟨1 + (ℓ - 1 - 1) + 1 + 2, by omega, by
            rw [app_gt (by omega)]; simp⟩⟩
        · exact ⟨⟨2, by omega, hCv 2 (by omega)⟩, ⟨0, by omega, by
            rw [app_le (by omega), hUv 0 (by omega)]; simp⟩⟩
        · exact ⟨⟨i + 1, by omega, hCt⟩, ⟨1, by omega, by
            rw [app_le (by omega), hUv 1 (by omega)]; simp⟩⟩
      · intro a j ha hj e
        rw [hUv a ha] at e
        interval_cases j
        · rw [pair2_zero] at e
          split_ifs at e with e0 e1
          · exact hbp2 e.symm
          · exact c.bT (e ▸ htT)
          · exact hsb (a - 1) (by omega) e
        · rw [pair2_one] at e
          split_ifs at e with e0 e1
          · have := hp.inj 2 0 (by omega) (by omega) e; omega
          · exact c.p0N.1 (e ▸ htT)
          · exact c.p0N.1 (e ▸ hsT (a - 1) (by omega) (by omega))
      · intro a j ha hj
        rw [hUv a ha]
        interval_cases j
        · rw [pair2_zero]
          split_ifs with e0 e1
          · subst e0
            exact iff_of_false (fun hh => hh.2 hp2b) (by (first | omega | (simp <;> omega)))
          · subst e1
            exact iff_of_false (fun hh => hh.2 htb) (by omega)
          · rw [hsadjb (a - 1) (by omega)]; omega
        · rw [pair2_one]
          split_ifs with e0 e1
          · subst e0
            exact iff_of_true ((SimpleGraph.compl_adj G _ _).mpr
              ⟨fun e => by have := hp.inj 2 0 (by omega) (by omega) e; omega,
                fun hh => hp02 hh.symm⟩) (Or.inr ⟨rfl, rfl⟩)
          · subst e1
            exact iff_of_false (fun hh => hh.2 htp0) (by omega)
          · exact iff_of_false (fun hh => hh.2 (h.adjT c.p0N
              (hsT (a - 1) (by omega) (by omega))).symm) (by (first | omega | (simp <;> omega)))
    · have := apex_even h.bergec.1 hU (by omega) b ?_ ?_ ?_ ?_
      · obtain ⟨r, hr⟩ := this
        obtain ⟨r', hr'⟩ := hlodd
        omega
      · intro u hu e
        rw [hUv u hu] at e
        split_ifs at e with e0 e1
        · exact hbp2 e
        · exact c.bT (e ▸ htT)
        · exact hsb (u - 1) (by omega) e.symm
      · rw [hUv 0 (by omega)]; simp only [if_true]
        exact (SimpleGraph.compl_adj G _ _).mpr ⟨hbp2, fun hh => hp2b hh.symm⟩
      · rw [hUv _ le_rfl]
        simp only [show 1 + (ℓ - 1 - 1) + 1 ≠ 0 by omega, show 1 + (ℓ - 1 - 1) + 1 ≠ 1 by omega,
          if_false]
        rw [SimpleGraph.adj_comm, hsadjb _ (by omega)]; omega
      · intro u hu1 hu2
        rw [hUv u hu2.le]
        split_ifs with e0 e1
        · omega
        · exact fun hh => hh.2 htb.symm
        · rw [SimpleGraph.adj_comm, hsadjb (u - 1) (by omega)]; omega
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace Ctx
theorem cfg_false (h : Ctx G T) {p : ℕ → V} {n : ℕ} {a b : V} (c : Cfg G T p n a b)
    (hIH : IHm G T (img p n ∪ {a, b}).card) : False := by
  have hn4 := c.n4 h
  have hp := c.ip
  by_cases haP : ∀ t, t ≤ n → p t ≠ a
  · by_cases hbP : ∀ t, t ≤ n → p t ≠ b
    · exact h.caseA c hIH haP hbP
    · push Not at hbP
      obtain ⟨t, htn, hpt⟩ := hbP
      have ht : t = n - 1 := by
        have := (hp.adj t n htn le_rfl).mp (hpt ▸ c.bn); omega
      subst ht hpt
      refine h.caseB c.rev ?_
      intro t ht e
      exact haP (n - t) (by omega) e
  · push Not at haP
    obtain ⟨t, htn, hpt⟩ := haP
    have ht : t = 1 := by
      have := (hp.adj 0 t (by omega) htn).mp (hpt ▸ c.pa); omega
    subst ht hpt
    by_cases hbP : ∀ t, t ≤ n → p t ≠ b
    · exact h.caseB c hbP
    · push Not at hbP
      obtain ⟨t, htn, hpt⟩ := hbP
      have ht : t = n - 1 := by
        have := (hp.adj t n htn le_rfl).mp (hpt ▸ c.bn); omega
      subst ht hpt
      have := (hp.adj 1 (n - 1) (by omega) (by omega)).mp c.ab
      omega
theorem IHm_all (h : Ctx G T) : ∀ M, IHm G T M := by
  intro M
  induction M with
  | zero => intro p n q k _ _ _ _ hc; omega
  | succ M ih =>
    intro p n q k hp hn hq hk hc
    obtain ⟨hk3, hz⟩ := h.claim1 hq hk
    subst hk3
    have hn3 := h.outer3 hp
    have hn4 : 4 ≤ n := by obtain ⟨r, hr⟩ := hn; omega
    have hip : IP G p n := hp.1
    have hp0 : XC G T (p 0) := hp.2.2.1
    have hpn : XC G T (p n) := hp.2.2.2.1
    have hiq : IP G q 3 := hq.1
    have hqint := hq.2.2.2.2
    have hne : p 0 ≠ p n := fun e => by have := hip.inj 0 n (by omega) le_rfl e; omega
    have hna : ¬ G.Adj (p 0) (p n) := fun hh => by
      have := (hip.adj 0 n (by omega) le_rfl).mp hh; omega
    have hz0 : Zs G T (p 0) := ⟨hp0, p n, hpn, hne.symm, fun hh => hna hh.symm⟩
    have hzn : Zs G T (p n) := ⟨hpn, p 0, hp0, hne, hna⟩
    have h1 := hqint 1 (by omega) (by omega)
    have h2 := hqint 2 (by omega) (by omega)
    have h12 : G.Adj (q 1) (q 2) := (hiq.adj 1 2 (by omega) (by omega)).mpr (by omega)
    have hsub : (img p n ∪ {q 1, q 2}).card ≤ M := by
      have : img p n ∪ {q 1, q 2} ⊆ img p n ∪ img q 3 := by
        refine Finset.union_subset_union_right ?_
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_img]
        rcases hx with rfl | rfl
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      have := Finset.card_le_card this
      omega
    have hsub' : (img p n ∪ {q 2, q 1}).card ≤ M := by rw [Finset.pair_comm]; exact hsub
    have hmono : ∀ m, m ≤ M → IHm G T m := fun m hm p' n' q' k' a1 a2 a3 a4 a5 =>
      ih p' n' q' k' a1 a2 a3 a4 (by omega)
    by_cases hA : G.Adj (p 0) (q 1)
    · have hB0 : ¬ G.Adj (p 0) (q 2) := (hz _ hz0).mp hA
      by_cases hC : G.Adj (p n) (q 1)
      · exact hna (h.cl (q 1) h1.1 h1.2 (p 0) (p n) hp0 hpn hA.symm hC.symm hne)
      · have hD : G.Adj (p n) (q 2) := by
          by_contra x; exact hC ((hz _ hzn).mpr x)
        exact h.cfg_false (a := q 1) (b := q 2)
          ⟨hp, hn, h1.1, h1.2, h2.1, h2.2, h12, hA, hB0, hD.symm, fun hh => hC hh.symm⟩
          (hmono _ hsub)
    · have hA2 : G.Adj (p 0) (q 2) := by
        by_contra x; exact hA ((hz _ hz0).mpr x)
      by_cases hC : G.Adj (p n) (q 2)
      · exact hna (h.cl (q 2) h2.1 h2.2 (p 0) (p n) hp0 hpn hA2.symm hC.symm hne)
      · have hD : G.Adj (p n) (q 1) := (hz _ hzn).mpr hC
        exact h.cfg_false (a := q 2) (b := q 1)
          ⟨hp, hn, h2.1, h2.2, h1.1, h1.2, h12.symm, hA2, hA, hD.symm, fun hh => hC hh.symm⟩
          (hmono _ hsub')
theorem claim2 (h : Ctx G T) (hodd : ∃ q k, Outer G T q k ∧ Odd k) :
    ∀ p n, Outer G T p n → Odd n := by
  intro p n hp
  by_contra hn
  rw [Nat.not_odd_iff_even] at hn
  obtain ⟨q, k, hq, hk⟩ := hodd
  exact h.IHm_all _ p n q k hp hn hq hk (Nat.lt_succ_self _)
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
theorem hole6 {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n13 : ¬ G.Adj v1 v3)
    (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5) (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5)
    (n35 : ¬ G.Adj v3 v5) :
    IHole G (app (f3 v0 v1 v2) 2 (f3 v3 v4 v5)) 6 := by
  have d02 : v0 ≠ v2 := fun e => n03 (e ▸ h23)
  have d35 : v3 ≠ v5 := fun e => n03 (e ▸ h50.symm)
  have d03 : v0 ≠ v3 := fun e => n13 (e ▸ h01.symm)
  have d04 : v0 ≠ v4 := fun e => n14 (e ▸ h01.symm)
  have d05 : v0 ≠ v5 := fun e => h50.ne e.symm
  have d13 : v1 ≠ v3 := fun e => n03 (e ▸ h01)
  have d14 : v1 ≠ v4 := fun e => n24 (e ▸ h12.symm)
  have d15 : v1 ≠ v5 := fun e => n25 (e ▸ h12.symm)
  have d23 : v2 ≠ v3 := h23.ne
  have d24 : v2 ≠ v4 := fun e => n14 (e ▸ h12)
  have d25 : v2 ≠ v5 := fun e => n15 (e ▸ h12)
  refine hole_of_append (IP3 h01 h12 n02 d02) (IP3 h34 h45 n35 d35) ?_ ?_ (by omega)
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> assumption
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> simp only [f3_0, f3_1, f3_2] <;>
      first
      | exact iff_of_false ‹_› (by simp)
      | exact iff_of_true h23 (by simp)
      | exact iff_of_true h50.symm (by simp)
namespace Ctx
theorem no_both (h : Ctx G T) (hall : ∀ p n, Outer G T p n → Odd n) {u x y w z : V}
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyw : G.Adj y w) (nuy : ¬ G.Adj u y)
    (nuw : ¬ G.Adj u w) (nxw : ¬ G.Adj x w) (hu : XC G T u) (hw : XC G T w)
    (hx : x ∉ T ∧ ¬ XC G T x) (hy : y ∉ T ∧ ¬ XC G T y) (hz : Zs G T z) (hzx : G.Adj z x)
    (hzy : G.Adj z y) : False := by
  have hO := outer4 hux hxy hyw nuy nuw nxw hu hw hx.1 hx.2 hy.1 hy.2
  have := (h.claim1 hO (hall _ _ hO)).2 z hz
  exact (this.mp hzx) hzy
theorem opp (h : Ctx G T) (hall : ∀ p n, Outer G T p n → Odd n) {p : ℕ → V}
    (hp : Outer G T p 3) {z u : V} (hz : Zs G T z) (hu : Zs G T u) (hne : u ≠ z)
    (hn : ¬ G.Adj u z) : (G.Adj u (p 1) ↔ ¬ G.Adj z (p 1)) := by
  have e := (h.claim1 hp (hall _ _ hp)).2
  have h1 := hp.2.2.2.2 1 (by omega) (by omega)
  have h2 := hp.2.2.2.2 2 (by omega) (by omega)
  constructor
  · intro hu1 hz1; exact hn (h.cl (p 1) h1.1 h1.2 u z hu.1 hz.1 hu1.symm hz1.symm hne)
  · intro hz1
    by_contra hu1
    have hu2 : G.Adj u (p 2) := by by_contra x; exact hu1 ((e u hu).mpr x)
    have hz2 : G.Adj z (p 2) := by by_contra x; exact hz1 ((e z hz).mpr x)
    exact hn (h.cl (p 2) h2.1 h2.2 u z hu.1 hz.1 hu2.symm hz2.symm hne)
theorem partner (h : Ctx G T) (hall : ∀ p n, Outer G T p n → Odd n) {q r : ℕ → V}
    (hq : Outer G T q 3) (hr : Outer G T r 3) {z : V} (hz : Zs G T z) :
    ∃ u, Zs G T u ∧ ¬ G.Adj z u ∧ (G.Adj u (q 1) ↔ ¬ G.Adj z (q 1)) ∧
      (G.Adj u (r 1) ↔ ¬ G.Adj z (r 1)) := by
  obtain ⟨hzN, u, huN, hne, hn⟩ := hz
  have hu : Zs G T u := ⟨huN, z, hzN, hne.symm, fun hh => hn hh.symm⟩
  exact ⟨u, hu, fun hh => hn hh.symm, h.opp hall hq ⟨hzN, u, huN, hne, hn⟩ hu hne hn,
    h.opp hall hr ⟨hzN, u, huN, hne, hn⟩ hu hne hn⟩
theorem core3 (h : Ctx G T) (hall : ∀ p n, Outer G T p n → Odd n) {q r : ℕ → V}
    (hq : Outer G T q 3) (hr : Outer G T r 3) {a b c d : V}
    (za : Zs G T a) (zb : Zs G T b) (zc : Zs G T c) (zd : Zs G T d)
    (aq1 : G.Adj a (q 1)) (ar1 : G.Adj a (r 1)) (bq1 : ¬ G.Adj b (q 1)) (br1 : ¬ G.Adj b (r 1))
    (cq1 : G.Adj c (q 1)) (cr1 : ¬ G.Adj c (r 1)) (dq1 : ¬ G.Adj d (q 1)) (dr1 : G.Adj d (r 1))
    (ab : ¬ G.Adj a b) (cd : ¬ G.Adj c d) : False := by
  have eq := (h.claim1 hq (hall _ _ hq)).2
  have er := (h.claim1 hr (hall _ _ hr)).2
  have hq1 := hq.2.2.2.2 1 (by omega) (by omega)
  have hq2 := hq.2.2.2.2 2 (by omega) (by omega)
  have hr1 := hr.2.2.2.2 1 (by omega) (by omega)
  have hr2 := hr.2.2.2.2 2 (by omega) (by omega)
  have hqq : G.Adj (q 1) (q 2) := (hq.1.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have hrr : G.Adj (r 1) (r 2) := (hr.1.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have aq2 : ¬ G.Adj a (q 2) := (eq a za).mp aq1
  have ar2 : ¬ G.Adj a (r 2) := (er a za).mp ar1
  have bq2 : G.Adj b (q 2) := by by_contra x; exact bq1 ((eq b zb).mpr x)
  have br2 : G.Adj b (r 2) := by by_contra x; exact br1 ((er b zb).mpr x)
  have cq2 : ¬ G.Adj c (q 2) := (eq c zc).mp cq1
  have cr2 : G.Adj c (r 2) := by by_contra x; exact cr1 ((er c zc).mpr x)
  have dq2 : G.Adj d (q 2) := by by_contra x; exact dq1 ((eq d zd).mpr x)
  have dr2 : ¬ G.Adj d (r 2) := (er d zd).mp dr1
  have ac : G.Adj a c := h.cl (q 1) hq1.1 hq1.2 a c za.1 zc.1 aq1.symm cq1.symm
    (fun e => cr1 (e ▸ ar1))
  have bc : G.Adj b c := h.cl (r 2) hr2.1 hr2.2 b c zb.1 zc.1 br2.symm cr2.symm
    (fun e => cq2 (e ▸ bq2))
  have n11 : ¬ G.Adj (q 1) (r 1) := fun hh =>
    h.no_both hall cq1 hh dr1.symm cr1 cd (fun h' => dq1 h'.symm) zc.1 zd.1 hq1 hr1 za aq1 ar1
  have n12 : ¬ G.Adj (q 1) (r 2) := fun hh =>
    h.no_both hall aq1 hh br2.symm ar2 ab (fun h' => bq1 h'.symm) za.1 zb.1 hq1 hr2 zc cq1 cr2
  have n21 : ¬ G.Adj (q 2) (r 1) := fun hh =>
    h.no_both hall bq2 hh ar1.symm br1 (fun h' => ab h'.symm) (fun h' => aq2 h'.symm) zb.1 za.1
      hq2 hr1 zd dq2 dr1
  have n22 : ¬ G.Adj (q 2) (r 2) := fun hh =>
    h.no_both hall dq2 hh cr2.symm dr2 (fun h' => cd h'.symm) (fun h' => cq2 h'.symm) zd.1 zc.1
      hq2 hr2 zb bq2 br2
  have hC := hole6 (G := G) br2.symm bq2 hqq.symm aq1.symm ar1 hrr (fun h' => n22 h'.symm)
    (fun h' => n12 h'.symm) (fun h' => ar2 h'.symm) bq1 (fun h' => ab h'.symm) br1
    (fun h' => aq2 h'.symm) n21 n11
  have cne : ∀ x, ¬ XC G T x → c ≠ x := fun x hx e => hx (e ▸ zc.1)
  refine F7.noOW h.f7 (oddWheel_of_IHole hC (by omega) (AC.of_subsingleton G c) ?_ 0 3
    (by omega) (by omega) ?_ ?_ ?_ ?_ 0 1 odd_one (by omega) ?_ ?_ ?_)
  · intro i hi
    rw [Finset.mem_singleton]
    interval_cases i
    · exact fun e => cne _ hr2.2 e.symm
    · exact fun e => cq2 (e ▸ bq2)
    · exact fun e => cne _ hq2.2 e.symm
    · exact fun e => cne _ hq1.2 e.symm
    · exact fun e => cr1 (e ▸ ar1)
    · exact fun e => cne _ hr1.2 e.symm
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; exact cr2.symm
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; exact bc
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; exact cq1.symm
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; exact ac
  · intro t ht y hy; rw [Finset.mem_singleton] at hy; subst hy
    interval_cases t
    · exact cr2.symm
    · exact bc
  · intro hh; exact cr1 (hh c (Finset.mem_singleton_self c)).symm
  · intro hh; exact cq2 (hh c (Finset.mem_singleton_self c)).symm
theorem claim3 (h : Ctx G T) (hall : ∀ p n, Outer G T p n → Odd n) {q r : ℕ → V}
    (hq : Outer G T q 3) (hr : Outer G T r 3) :
    (∀ z, Zs G T z → (G.Adj z (r 1) ↔ G.Adj z (q 1))) ∨
      (∀ z, Zs G T z → (G.Adj z (r 1) ↔ ¬ G.Adj z (q 1))) := by
  by_contra H
  rw [not_or] at H
  obtain ⟨H1, H2⟩ := H
  push Not at H1 H2
  obtain ⟨z1, hz1, H1⟩ := H1
  obtain ⟨z2, hz2, H2⟩ := H2
  obtain ⟨u1, hu1, n1, e1q, e1r⟩ := h.partner hall hq hr hz1
  obtain ⟨u2, hu2, n2, e2q, e2r⟩ := h.partner hall hq hr hz2
  have n1' : ¬ G.Adj u1 z1 := fun hh => n1 hh.symm
  have n2' : ¬ G.Adj u2 z2 := fun hh => n2 hh.symm
  rcases H2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> rcases H1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
  · exact h.core3 hall hq hr hz2 hu2 hu1 hz1 b2 a2 (fun hh => e2q.mp hh b2)
      (fun hh => e2r.mp hh a2) (e1q.mpr b1) (fun hh => e1r.mp hh a1) b1 a1 n2 n1'
  · exact h.core3 hall hq hr hz2 hu2 hz1 hu1 b2 a2 (fun hh => e2q.mp hh b2)
      (fun hh => e2r.mp hh a2) b1 a1 (fun hh => e1q.mp hh b1) (e1r.mpr a1) n2 n1
  · exact h.core3 hall hq hr hu2 hz2 hu1 hz1 (e2q.mpr b2) (e2r.mpr a2) b2 a2
      (e1q.mpr b1) (fun hh => e1r.mp hh a1) b1 a1 n2' n1'
  · exact h.core3 hall hq hr hu2 hz2 hz1 hu1 (e2q.mpr b2) (e2r.mpr a2) b2 a2
      b1 a1 (fun hh => e1q.mp hh b1) (e1r.mpr a1) n2' n1
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
def inA (G : SimpleGraph V) (T : Finset V) (q : ℕ → V) (v : V) : Prop :=
  Zs G T v ∧ G.Adj v (q 1)
def inB (G : SimpleGraph V) (T : Finset V) (q : ℕ → V) (v : V) : Prop :=
  Zs G T v ∧ ¬ G.Adj v (q 1)
def CC (G : SimpleGraph V) (T : Finset V) (q : ℕ → V) (v : V) : Prop :=
  v ∉ T ∧ ¬ XC G T v ∧ (∀ a, inA G T q a → G.Adj v a) ∧ (∀ b, inB G T q b → ¬ G.Adj v b)
def DD (G : SimpleGraph V) (T : Finset V) (q : ℕ → V) (v : V) : Prop :=
  v ∉ T ∧ ¬ XC G T v ∧ (∀ b, inB G T q b → G.Adj v b) ∧ (∀ a, inA G T q a → ¬ G.Adj v a)
structure S34 (G : SimpleGraph V) (T : Finset V) (q : ℕ → V) : Prop where
  h : Ctx G T
  hall : ∀ p n, Outer G T p n → Odd n
  hq : Outer G T q 3
namespace S34
variable {q : ℕ → V} (s : S34 G T q)
include s
theorem e1 : ∀ v, Zs G T v → (G.Adj v (q 1) ↔ ¬ G.Adj v (q 2)) :=
  (s.h.claim1 s.hq (s.hall _ _ s.hq)).2
theorem q0N : XC G T (q 0) := s.hq.2.2.1
theorem q3N : XC G T (q 3) := s.hq.2.2.2.1
theorem q1I : q 1 ∉ T ∧ ¬ XC G T (q 1) := s.hq.2.2.2.2 1 (by omega) (by omega)
theorem q2I : q 2 ∉ T ∧ ¬ XC G T (q 2) := s.hq.2.2.2.2 2 (by omega) (by omega)
theorem q03 : q 0 ≠ q 3 := fun e => by have := s.hq.1.inj 0 3 (by omega) (by omega) e; omega
theorem n03 : ¬ G.Adj (q 0) (q 3) := fun hh => by
  have := (s.hq.1.adj 0 3 (by omega) (by omega)).mp hh; omega
theorem A0 : inA G T q (q 0) :=
  ⟨⟨s.q0N, q 3, s.q3N, s.q03.symm, fun hh => s.n03 hh.symm⟩,
    (s.hq.1.adj 0 1 (by omega) (by omega)).mpr (by omega)⟩
theorem B3 : inB G T q (q 3) :=
  ⟨⟨s.q3N, q 0, s.q0N, s.q03, s.n03⟩, fun hh => by
    have := (s.hq.1.adj 3 1 (by omega) (by omega)).mp hh; omega⟩
theorem B2 {b : V} (hb : inB G T q b) : G.Adj b (q 2) := by
  by_contra x; exact hb.2 ((s.e1 b hb.1).mpr x)
theorem A2 {a : V} (ha : inA G T q a) : ¬ G.Adj a (q 2) := (s.e1 a ha.1).mp ha.2
theorem C1 : CC G T q (q 1) :=
  ⟨s.q1I.1, s.q1I.2, fun a ha => ha.2.symm, fun b hb hh => hb.2 hh.symm⟩
theorem D2 : DD G T q (q 2) :=
  ⟨s.q2I.1, s.q2I.2, fun b hb => (s.B2 hb).symm, fun a ha hh => s.A2 ha hh.symm⟩
theorem Acl {a a' : V} (ha : inA G T q a) (ha' : inA G T q a') (hne : a ≠ a') : G.Adj a a' :=
  s.h.cl (q 1) s.q1I.1 s.q1I.2 a a' ha.1.1 ha'.1.1 ha.2.symm ha'.2.symm hne
theorem Bcl {b b' : V} (hb : inB G T q b) (hb' : inB G T q b') (hne : b ≠ b') : G.Adj b b' :=
  s.h.cl (q 2) s.q2I.1 s.q2I.2 b b' hb.1.1 hb'.1.1 (s.B2 hb).symm (s.B2 hb').symm hne
theorem CD {v : V} (hC : CC G T q v) (hD : DD G T q v) : False :=
  hD.2.2.2 _ s.A0 (hC.2.2.1 _ s.A0)
theorem partnerB {b : V} (hb : inB G T q b) : ∃ a, inA G T q a ∧ ¬ G.Adj a b ∧ a ≠ b := by
  obtain ⟨⟨hbN, u, huN, hne, hn⟩, hb1⟩ := hb
  have hu : Zs G T u := ⟨huN, b, hbN, hne.symm, fun hh => hn hh.symm⟩
  by_cases hu1 : G.Adj u (q 1)
  · exact ⟨u, ⟨hu, hu1⟩, hn, hne⟩
  · exact absurd (s.Bcl ⟨hu, hu1⟩ ⟨⟨hbN, u, huN, hne, hn⟩, hb1⟩ hne) hn
theorem partnerA {a : V} (ha : inA G T q a) : ∃ b, inB G T q b ∧ ¬ G.Adj b a ∧ b ≠ a := by
  obtain ⟨⟨haN, u, huN, hne, hn⟩, ha1⟩ := ha
  have hu : Zs G T u := ⟨huN, a, haN, hne.symm, fun hh => hn hh.symm⟩
  by_cases hu1 : G.Adj u (q 1)
  · exact absurd (s.Acl ⟨hu, hu1⟩ ⟨⟨haN, u, huN, hne, hn⟩, ha1⟩ hne) hn
  · exact ⟨u, ⟨hu, hu1⟩, hn, hne⟩
theorem fact {r : ℕ → V} {n : ℕ} (hr : Outer G T r n) :
    n = 3 ∧ ((inA G T q (r 0) ∧ CC G T q (r 1) ∧ DD G T q (r 2) ∧ inB G T q (r 3)) ∨
      (inB G T q (r 0) ∧ DD G T q (r 1) ∧ CC G T q (r 2) ∧ inA G T q (r 3))) := by
  obtain ⟨hn3, er⟩ := s.h.claim1 hr (s.hall _ _ hr)
  subst hn3
  refine ⟨rfl, ?_⟩
  have hip := hr.1
  have r1 := hr.2.2.2.2 1 (by omega) (by omega)
  have r2 := hr.2.2.2.2 2 (by omega) (by omega)
  have hr0 : XC G T (r 0) := hr.2.2.1
  have hr3 : XC G T (r 3) := hr.2.2.2.1
  have d03 : r 0 ≠ r 3 := fun e => by have := hip.inj 0 3 (by omega) (by omega) e; omega
  have n03 : ¬ G.Adj (r 0) (r 3) := fun hh => by
    have := (hip.adj 0 3 (by omega) (by omega)).mp hh; omega
  have z0 : Zs G T (r 0) := ⟨hr0, r 3, hr3, d03.symm, fun hh => n03 hh.symm⟩
  have z3 : Zs G T (r 3) := ⟨hr3, r 0, hr0, d03, n03⟩
  have a01 : G.Adj (r 0) (r 1) := (hip.adj 0 1 (by omega) (by omega)).mpr (by omega)
  have n31 : ¬ G.Adj (r 3) (r 1) := fun hh => by
    have := (hip.adj 3 1 (by omega) (by omega)).mp hh; omega
  rcases s.h.claim3 s.hall s.hq hr with H | H
  · refine Or.inl ⟨⟨z0, (H _ z0).mp a01⟩, ⟨r1.1, r1.2, fun a ha => ((H a ha.1).mpr ha.2).symm,
      fun b hb hh => hb.2 ((H b hb.1).mp hh.symm)⟩, ⟨r2.1, r2.2, fun b hb => ?_, fun a ha hh =>
      (er a ha.1).mp ((H a ha.1).mpr ha.2) hh.symm⟩, ⟨z3, fun hh => n31 ((H _ z3).mpr hh)⟩⟩
    by_contra x
    exact hb.2 ((H b hb.1).mp ((er b hb.1).mpr (fun hh => x hh.symm)))
  · refine Or.inr ⟨⟨z0, (H _ z0).mp a01⟩, ⟨r1.1, r1.2, fun b hb => ((H b hb.1).mpr hb.2).symm,
      fun a ha hh => (H a ha.1).mp hh.symm ha.2⟩, ⟨r2.1, r2.2, fun a ha => ?_, fun b hb hh =>
      (er b hb.1).mp ((H b hb.1).mpr hb.2) hh.symm⟩, ⟨z3, ?_⟩⟩
    · by_contra x
      exact (H a ha.1).mp ((er a ha.1).mpr (fun hh => x hh.symm)) ha.2
    · by_contra x
      exact n31 ((H _ z3).mpr x)
theorem path_out (S : Finset V) (hS : Conn G S) (hSn : ∀ x ∈ S, x ∉ T ∧ ¬ XC G T x) {a b f g : V}
    (ha : XC G T a) (hb : XC G T b) (hab : a ≠ b) (hn : ¬ G.Adj a b) (hf : f ∈ S) (hg : g ∈ S)
    (haf : G.Adj a f) (hbg : G.Adj b g) :
    ∃ r, Outer G T r 3 ∧ r 0 = a ∧ r 3 = b ∧ r 1 ∈ S ∧ r 2 ∈ S := by
  have haS : a ∉ S := fun hh => (hSn a hh).2 ha
  have hbS : b ∉ S := fun hh => (hSn b hh).2 hb
  obtain ⟨ℓ, r, hr, hr0, hrl, hl, hrS⟩ := path_through hS haS hbS hab hn hf hg haf hbg
  have hO : Outer G T r ℓ := ⟨hr, hl, by rw [hr0]; exact ha, by rw [hrl]; exact hb,
    fun t h1 h2 => hSn _ (hrS t h1 h2)⟩
  obtain ⟨h3, -⟩ := s.fact hO
  subst h3
  exact ⟨r, hO, hr0, hrl, hrS 1 (by omega) (by omega), hrS 2 (by omega) (by omega)⟩
theorem rev_inA (v : V) : inA G T (fun t => q (3 - t)) v ↔ inB G T q v := by
  show Zs G T v ∧ G.Adj v (q 2) ↔ Zs G T v ∧ ¬ G.Adj v (q 1)
  constructor
  · rintro ⟨hz, h2⟩; exact ⟨hz, fun h1 => (s.e1 v hz).mp h1 h2⟩
  · rintro ⟨hz, h1⟩; exact ⟨hz, by by_contra x; exact h1 ((s.e1 v hz).mpr x)⟩
theorem rev_inB (v : V) : inB G T (fun t => q (3 - t)) v ↔ inA G T q v := by
  show Zs G T v ∧ ¬ G.Adj v (q 2) ↔ Zs G T v ∧ G.Adj v (q 1)
  constructor
  · rintro ⟨hz, h2⟩; exact ⟨hz, by by_contra x; exact h2 (by
      by_contra y; exact x ((s.e1 v hz).mpr y))⟩
  · rintro ⟨hz, h1⟩; exact ⟨hz, (s.e1 v hz).mp h1⟩
theorem rev_CC (v : V) : CC G T (fun t => q (3 - t)) v ↔ DD G T q v := by
  unfold CC DD; simp only [s.rev_inA, s.rev_inB]
theorem rev_DD (v : V) : DD G T (fun t => q (3 - t)) v ↔ CC G T q v := by
  unfold CC DD; simp only [s.rev_inA, s.rev_inB]
theorem rev : S34 G T (fun t => q (3 - t)) := ⟨s.h, s.hall, s.hq.rev⟩
end S34
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S34
variable {q : ℕ → V} (s : S34 G T q)
include s
theorem hFK {K : Finset V} (hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v))
    {v0 x : V} (hx : x ∈ comp G Kᶜ v0) :
    x ∉ T ∧ ¬ XC G T x ∧ ¬ CC G T q x ∧ ¬ DD G T q x := by
  have := comp_sub hx
  rw [Finset.mem_compl, hK] at this
  push Not at this
  exact this
theorem only {K : Finset V} (hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v))
    {v0 x w : V} (hx : x ∈ insert w (comp G Kᶜ v0)) (hxc : CC G T q x ∨ DD G T q x) : x = w := by
  rcases Finset.mem_insert.mp hx with h | h
  · exact h
  · have := s.hFK hK h
    rcases hxc with hc | hd
    · exact absurd hc this.2.2.1
    · exact absurd hd this.2.2.2
theorem final_C {K : Finset V}
    (hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v)) {v0 : V} (hv0 : v0 ∉ K)
    {c : V} (hcC : CC G T q c) (hcat : ∃ f ∈ comp G Kᶜ v0, G.Adj c f) : AdmitsStarCutset G := by
  set F := comp G Kᶜ v0 with hFdef
  have hFn : ∀ x ∈ F, x ∉ T ∧ ¬ XC G T x := fun x hx => ⟨(s.hFK hK hx).1, (s.hFK hK hx).2.1⟩
  have hFc : Conn G F := comp_conn
  have hins : ∀ w, w ∉ T → ¬ XC G T w → ∀ x ∈ insert w F, x ∉ T ∧ ¬ XC G T x := by
    intro w h1 h2 x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ⟨h1, h2⟩
    · exact hFn x h
  have hKN : ∀ x, XC G T x → x ∈ K := fun x hx => (hK x).mpr (Or.inr (Or.inl hx))
  have hnotF : ∀ x, XC G T x → x ∉ F := fun x hx h => (s.hFK hK h).2.1 hx
  have two : ∀ w r, Outer G T r 3 → r 1 ∈ insert w F → r 2 ∈ insert w F → False := by
    intro w r hr h1 h2
    obtain ⟨-, hf⟩ := s.fact hr
    have e1 : r 1 = w := s.only hK h1 (hf.elim (fun hf => Or.inl hf.2.1) (fun hf => Or.inr hf.2.1))
    have e2 : r 2 = w := s.only hK h2
      (hf.elim (fun hf => Or.inr hf.2.2.1) (fun hf => Or.inl hf.2.2.1))
    have := hr.1.inj 1 2 (by omega) (by omega) (e1.trans e2.symm)
    omega
  obtain ⟨fc, hfc, hcfc⟩ := hcat
  have noB : ∀ b, inB G T q b → ¬ ∃ f ∈ F, G.Adj b f := by
    rintro b hb ⟨g, hg, hbg⟩
    obtain ⟨a, ha, hab, hne⟩ := s.partnerB hb
    obtain ⟨r, hr, -, -, h1, h2⟩ := s.path_out (insert c F) (Conn.insert hFc c fc hfc hcfc)
      (hins c hcC.1 hcC.2.1) ha.1.1 hb.1.1 hne hab (Finset.mem_insert_self c F)
      (Finset.mem_insert_of_mem hg) (hcC.2.2.1 a ha).symm hbg
    exact two c r hr h1 h2
  by_cases hD : ∃ d, DD G T q d ∧ ∃ f ∈ F, G.Adj d f
  · obtain ⟨d, hdD, fd, hfd, hdfd⟩ := hD
    have noA : ∀ a, inA G T q a → ¬ ∃ f ∈ F, G.Adj a f := by
      rintro a ha ⟨g, hg, hag⟩
      obtain ⟨b, hb, hba, hne⟩ := s.partnerA ha
      obtain ⟨r, hr, -, -, h1, h2⟩ := s.path_out (insert d F) (Conn.insert hFc d fd hfd hdfd)
        (hins d hdD.1 hdD.2.1) hb.1.1 ha.1.1 hne hba (Finset.mem_insert_self d F)
        (Finset.mem_insert_of_mem hg) (hdD.2.2.1 b hb).symm hag
      exact two d r hr h1 h2
    have hS : Conn G (insert c (insert d F)) :=
      Conn.insert (Conn.insert hFc d fd hfd hdfd) c fc (Finset.mem_insert_of_mem hfc) hcfc
    have hSn : ∀ x ∈ insert c (insert d F), x ∉ T ∧ ¬ XC G T x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ⟨hcC.1, hcC.2.1⟩
      · exact hins d hdD.1 hdD.2.1 x h
    obtain ⟨r, hr, hr0, hr3, h1, h2⟩ := s.path_out _ hS hSn s.q0N s.q3N s.q03 s.n03
      (Finset.mem_insert_self c _) (Finset.mem_insert_of_mem (Finset.mem_insert_self d F))
      (hcC.2.2.1 _ s.A0).symm (hdD.2.2.1 _ s.B3).symm
    obtain ⟨-, hf⟩ := s.fact hr
    rcases hf with ⟨-, hC1, hD2, -⟩ | ⟨hB0, -⟩
    · have e1 : r 1 = c := by
        rcases Finset.mem_insert.mp h1 with h | h
        · exact h
        · rcases Finset.mem_insert.mp h with h' | h'
          · exact absurd (h' ▸ hdD) (fun hh => s.CD hC1 hh)
          · exact absurd hC1 (s.hFK hK h').2.2.1
      have e2 : r 2 = d := by
        rcases Finset.mem_insert.mp h2 with h | h
        · exact absurd (h ▸ hcC) (fun hh => s.CD hh hD2)
        · rcases Finset.mem_insert.mp h with h' | h'
          · exact h'
          · exact absurd hD2 (s.hFK hK h').2.2.2
      have hcd : G.Adj c d := by
        have := (hr.1.adj 1 2 (by omega) (by omega)).mpr (by omega)
        rwa [e1, e2] at this
      have hFne : F.Nonempty := ⟨fc, hfc⟩
      have hcne : ∀ x y : V, x ≠ y → ¬ G.Adj x y → Gᶜ.Adj x y := fun x y h1 h2 =>
        (SimpleGraph.compl_adj G x y).mpr ⟨h1, h2⟩
      have hdT : ∃ x ∈ T, Gᶜ.Adj d x := by
        by_contra hh
        push Not at hh
        exact hdD.2.1 ⟨hdD.1, fun x hx => by
          by_contra hn; exact hh x hx (hcne d x (fun e => hdD.1 (e ▸ hx)) hn)⟩
      have hcT : ∃ x ∈ T, Gᶜ.Adj c x := by
        by_contra hh
        push Not at hh
        exact hcC.2.1 ⟨hcC.1, fun x hx => by
          by_contra hn; exact hh x hx (hcne c x (fun e => hcC.1 (e ▸ hx)) hn)⟩
      have hdF : d ∉ F := fun hh => (s.hFK hK hh).2.2.2 hdD
      have hcF : c ∉ F := fun hh => (s.hFK hK hh).2.2.1 hcC
      obtain ⟨y, hyF, hy⟩ := ep24 s.h.f7c d (q 0) (q 3) c
        (hcne _ _ (fun e => hdD.2.1 (e ▸ s.q0N)) (hdD.2.2.2 _ s.A0))
        (hcne _ _ s.q03 s.n03)
        (hcne _ _ (fun e => hcC.2.1 (e ▸ s.q3N)) (fun hh => hcC.2.2.2 _ s.B3 hh.symm))
        (fun hh => hh.2 (hdD.2.2.1 _ s.B3)) (fun hh => hh.2 hcd.symm)
        (fun hh => hh.2 (hcC.2.2.1 _ s.A0).symm)
        T F (Finset.disjoint_left.mpr fun x hx hxF => (s.hFK hK hxF).1 hx)
        (conn_of_AC s.h.ac) (AC_of_conn hFne (by rw [compl_compl]; exact hFc))
        hdD.1 s.q0N.1 s.q3N.1 hcC.1 hdF (hnotF _ s.q0N) (hnotF _ s.q3N) hcF
        (fun y hy => hcne _ _ (fun e => hnotF _ s.q0N (e ▸ hy)) (fun hh => noA _ s.A0 ⟨y, hy, hh⟩))
        (fun y hy => hcne _ _ (fun e => hnotF _ s.q3N (e ▸ hy)) (fun hh => noB _ s.B3 ⟨y, hy, hh⟩))
        (fun x hx hh => hh.2 (s.q0N.2 x hx)) (fun x hx hh => hh.2 (s.q3N.2 x hx))
        (fun hh => (hh fd hfd).2 hdfd) (fun hh => (hh fc hfc).2 hcfc) hdT hcT
      exact absurd (⟨(s.hFK hK hyF).1, fun x hx => by
        by_contra hn; exact hy x hx (hcne y x (fun e => (s.hFK hK hyF).1 (e ▸ hx)) hn)⟩ : XC G T y) (s.hFK hK hyF).2.1
    · exact absurd s.A0.2 (hr0 ▸ hB0).2
  · push Not at hD
    refine star_of_comp K v0 hv0 (q 0) (q 2) (hKN _ s.q0N) ((hK _).mpr (Or.inr (Or.inr
      (Or.inr s.D2)))) (fun e => by have := s.hq.1.inj 2 0 (by omega) (by omega) e; omega)
      (fun f hf hh => hD _ s.D2 f hf hh) ?_
    intro x hx hxq ⟨f, hf, hxf⟩
    rcases (hK x).mp hx with hxT | hxN | hxC | hxD
    · exact s.h.adjT s.q0N hxT
    · by_cases hz : Zs G T x
      · by_cases hx1 : G.Adj x (q 1)
        · exact s.Acl s.A0 ⟨hz, hx1⟩ (Ne.symm hxq)
        · exact absurd ⟨f, hf, hxf⟩ (noB x ⟨hz, hx1⟩)
      · by_contra hn
        exact hz ⟨hxN, q 0, s.q0N, Ne.symm hxq, hn⟩
    · exact (hxC.2.2.1 _ s.A0).symm
    · exact absurd hxf (hD x hxD f hf)
end S34
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S34
variable {q : ℕ → V} (s : S34 G T q)
include s
theorem final_none {K : Finset V}
    (hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v)) {v0 : V} (hv0 : v0 ∉ K)
    (hnc : ∀ c, CC G T q c → ∀ f ∈ comp G Kᶜ v0, ¬ G.Adj c f)
    (hnd : ∀ d, DD G T q d → ∀ f ∈ comp G Kᶜ v0, ¬ G.Adj d f) : AdmitsStarCutset G := by
  set F := comp G Kᶜ v0 with hFdef
  have hFn : ∀ x ∈ F, x ∉ T ∧ ¬ XC G T x := fun x hx => ⟨(s.hFK hK hx).1, (s.hFK hK hx).2.1⟩
  have hFc : Conn G F := comp_conn
  have hKN : ∀ x, XC G T x → x ∈ K := fun x hx => (hK x).mpr (Or.inr (Or.inl hx))
  have hq1K : q 1 ∈ K := (hK _).mpr (Or.inr (Or.inr (Or.inl s.C1)))
  have hcl : ∀ x y, XC G T x → XC G T y → x ≠ y → (∃ f ∈ F, G.Adj x f) →
      (∃ f ∈ F, G.Adj y f) → G.Adj x y := by
    rintro x y hx hy hxy ⟨f, hf, hxf⟩ ⟨g, hg, hyg⟩
    by_contra hn
    obtain ⟨r, hr, -, -, h1, -⟩ := s.path_out F hFc hFn hx hy hxy hn hf hg hxf hyg
    obtain ⟨-, hf'⟩ := s.fact hr
    have := s.hFK hK h1
    rcases hf' with hf' | hf'
    · exact this.2.2.1 hf'.2.1
    · exact this.2.2.2 hf'.2.1
  by_cases hY : ∃ y, XC G T y ∧ ∃ f ∈ F, G.Adj y f
  · obtain ⟨y, hyN, hyat⟩ := hY
    refine star_of_comp K v0 hv0 y (q 1) (hKN y hyN) hq1K (fun e => s.q1I.2 (e ▸ hyN))
      (fun f hf hh => hnc _ s.C1 f hf hh) ?_
    intro x hx hxy hxat
    rcases (hK x).mp hx with hxT | hxN | hxC | hxD
    · exact s.h.adjT hyN hxT
    · exact hcl y x hyN hxN (Ne.symm hxy) hyat hxat
    · obtain ⟨f, hf, hh⟩ := hxat; exact absurd hh (hnc x hxC f hf)
    · obtain ⟨f, hf, hh⟩ := hxat; exact absurd hh (hnd x hxD f hf)
  · push Not at hY
    refine star_of_comp K v0 hv0 (q 0) (q 1) (hKN _ s.q0N) hq1K
      (fun e => by have := s.hq.1.inj 1 0 (by omega) (by omega) e; omega)
      (fun f hf hh => hnc _ s.C1 f hf hh) ?_
    intro x hx hxy ⟨f, hf, hh⟩
    rcases (hK x).mp hx with hxT | hxN | hxC | hxD
    · exact s.h.adjT s.q0N hxT
    · exact absurd hh (hY x hxN f hf)
    · exact absurd hh (hnc x hxC f hf)
    · exact absurd hh (hnd x hxD f hf)
theorem dominant {K : Finset V}
    (hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v)) (hfull : ∀ v, v ∈ K) :
    IsDominantPair G (q 0) (q 3) := by
  refine ⟨s.q03, s.n03, fun v hv0 hv3 => ?_⟩
  rcases (hK v).mp (hfull v) with hvT | hvN | hvC | hvD
  · exact Or.inl (s.h.adjT s.q0N hvT).symm
  · by_cases hz : Zs G T v
    · by_cases hv1 : G.Adj v (q 1)
      · exact Or.inl (s.Acl ⟨hz, hv1⟩ s.A0 hv0)
      · exact Or.inr (s.Bcl ⟨hz, hv1⟩ s.B3 hv3)
    · left
      by_contra hn
      exact hz ⟨hvN, q 0, s.q0N, Ne.symm hv0, fun hh => hn hh.symm⟩
  · exact Or.inl (hvC.2.2.1 _ s.A0)
  · exact Or.inr (hvD.2.2.1 _ s.B3)
end S34
namespace Ctx
theorem case34' (h : Ctx G T) (hodd : ∃ p k, Outer G T p k ∧ Odd k) :
    AdmitsStarCutset G ∨ ∃ x y, IsDominantPair G x y := by
  classical
  have hall := h.claim2 hodd
  obtain ⟨q, k, hq, hk⟩ := hodd
  obtain ⟨hk3, -⟩ := h.claim1 hq hk
  subst hk3
  have s : S34 G T q := ⟨h, hall, hq⟩
  set K : Finset V :=
    Finset.univ.filter (fun v => v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v) with hKdef
  have hK : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T q v ∨ DD G T q v) := fun v => by
    simp [hKdef]
  by_cases hfull : ∀ v, v ∈ K
  · exact Or.inr ⟨q 0, q 3, s.dominant hK hfull⟩
  · left
    push Not at hfull
    obtain ⟨v0, hv0⟩ := hfull
    by_cases hc : ∃ c, CC G T q c ∧ ∃ f ∈ comp G Kᶜ v0, G.Adj c f
    · obtain ⟨c, hcC, hcat⟩ := hc
      exact s.final_C hK hv0 hcC hcat
    by_cases hd : ∃ d, DD G T q d ∧ ∃ f ∈ comp G Kᶜ v0, G.Adj d f
    · obtain ⟨d, hdD, hdat⟩ := hd
      have hK' : ∀ v, v ∈ K ↔ (v ∈ T ∨ XC G T v ∨ CC G T (fun t => q (3 - t)) v ∨
          DD G T (fun t => q (3 - t)) v) := fun v => by
        rw [hK, s.rev_CC, s.rev_DD]; tauto
      exact s.rev.final_C hK' hv0 ((s.rev_CC d).mpr hdD) hdat
    push Not at hc hd
    exact s.final_none hK hv0 hc hd
end Ctx
end SPGT.EP

set_option autoImplicit false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Ctx
variable {G : SimpleGraph V} {T : Finset V}
theorem case34 (h : Ctx G T) (hodd : ∃ p k, Outer G T p k ∧ Odd k) :
    AdmitsStarCutset G ∨ ∃ x y, IsDominantPair G x y := h.case34' hodd
end Ctx
end SPGT.EP


