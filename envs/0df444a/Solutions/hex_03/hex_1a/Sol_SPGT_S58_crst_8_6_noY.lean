-- Prove2me | solution 1 for SPGT.S58.crst_8_6_noY
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:54:11.076155+00:00
-- url     : https://prove2.me/submissions/9f5a3695-9f45-4396-bac7-a9d13503f43d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_06.hex_18.Thm_SPGT_Tools_lemma_2_6
import Theorems.hex_1a.hex_fb.Thm_SPGT_Tools_lemma_2_7_1
import Theorems.hex_11.hex_4d.Thm_SPGT_Tools_lemma_4_1
import Theorems.hex_9a.hex_d5.Thm_SPGT_Tools_lemma_4_5
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86b
theorem reach_inv {V : Type*} {G : SimpleGraph V} {X : Set V} (P : V → Prop)
    (hP : ∀ a b, a ∈ X → b ∈ X → G.Adj a b → P a → P b) {x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (h : (G.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩) (hPx : P x) : P y := by
  obtain ⟨p⟩ := h
  suffices H : ∀ (a b : X) (q : (G.induce X).Walk a b), P a.1 → P b.1 from H _ _ p hPx
  intro a b q
  induction q with
  | nil => exact id
  | cons hab _ ih => exact fun ha => ih (hP _ _ (Subtype.prop _) (Subtype.prop _) hab ha)
theorem reach_adj {V : Type*} {G : SimpleGraph V} {X : Set V} {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (h : G.Adj u v) : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (G := G.induce X) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h
theorem reach_mono {V : Type*} {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) (h : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce Y).Reachable ⟨u, hXY hu⟩ ⟨v, hXY hv⟩ := by
  have := reach_inv (G := G) (X := X)
    (fun z => ∃ hz : z ∈ Y, (G.induce Y).Reachable ⟨u, hXY hu⟩ ⟨z, hz⟩)
    (fun a b _ hb hab ⟨ha', hr⟩ => ⟨hXY hb, hr.trans (reach_adj ha' (hXY hb) hab)⟩) hu hv h
    ⟨hXY hu, SimpleGraph.Reachable.refl _⟩
  obtain ⟨_, hr⟩ := this
  exact hr
theorem conn_union {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : IsConnectedSet G S)
    (hT : IsConnectedSet G T) {x : V} (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  have key : ∀ u (hu : u ∈ S ∪ T), (G.induce (S ∪ T)).Reachable ⟨x, Or.inl hxS⟩ ⟨u, hu⟩ := by
    intro u hu
    rcases hu with hu | hu
    · exact reach_mono Set.subset_union_left hxS hu (hS x hxS u hu)
    · exact reach_mono Set.subset_union_right hxT hu (hT x hxT u hu)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_join {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : IsConnectedSet G S)
    (hT : IsConnectedSet G T) {s t : V} (hs : s ∈ S) (ht : t ∈ T) (hst : G.Adj s t) :
    IsConnectedSet G (S ∪ T) := by
  have key : ∀ u (hu : u ∈ S ∪ T), (G.induce (S ∪ T)).Reachable ⟨s, Or.inl hs⟩ ⟨u, hu⟩ := by
    intro u hu
    rcases hu with hu | hu
    · exact reach_mono Set.subset_union_left hs hu (hS s hs u hu)
    · exact (reach_adj (X := S ∪ T) (Or.inl hs) (Or.inr ht) hst).trans
        (reach_mono Set.subset_union_right ht hu (hT t ht u hu))
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_single {V : Type*} (G : SimpleGraph V) (v : V) : IsConnectedSet G {v} := by
  intro u hu w hw
  have h1 : u = v := hu
  have h2 : w = v := hw
  subst h1; subst h2
  exact SimpleGraph.Reachable.refl _
theorem conn_pair {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsConnectedSet G {u, v} := by
  have := conn_join (conn_single G u) (conn_single G v) rfl rfl h
  rwa [Set.singleton_union] at this
def rset {V : Type*} (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {y | ∃ (hx : x ∈ X) (hy : y ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩}
theorem rset_sub {V : Type*} {G : SimpleGraph V} {X : Set V} {x : V} : rset G X x ⊆ X :=
  fun _ ⟨_, hy, _⟩ => hy
theorem mem_rset_self {V : Type*} {G : SimpleGraph V} {X : Set V} {x : V} (hx : x ∈ X) :
    x ∈ rset G X x := ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_conn {V : Type*} {G : SimpleGraph V} {X : Set V} {x : V} (hx : x ∈ X) :
    IsConnectedSet G (rset G X x) := by
  have hxC := mem_rset_self (G := G) hx
  have key : ∀ u (hu : u ∈ rset G X x),
      (G.induce (rset G X x)).Reachable ⟨x, hxC⟩ ⟨u, hu⟩ := by
    intro u hu
    obtain ⟨_, huX, hr⟩ := hu
    have := reach_inv (G := G) (X := X)
      (fun z => ∃ hz : z ∈ rset G X x, (G.induce (rset G X x)).Reachable ⟨x, hxC⟩ ⟨z, hz⟩)
      (fun a b _ hb hab hPa => by
        obtain ⟨ha', hr'⟩ := hPa
        obtain ⟨_, _, hra⟩ := id ha'
        have hbC : b ∈ rset G X x := ⟨hx, hb, hra.trans (reach_adj _ hb hab)⟩
        exact ⟨hbC, hr'.trans (reach_adj ha' hbC hab)⟩) hx huX hr ⟨hxC, SimpleGraph.Reachable.refl _⟩
    obtain ⟨_, h⟩ := this
    exact h
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem comp_absorb {V : Type*} {G : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf G X C)
    (hD : IsConnectedSet G D) (hDX : D ⊆ X) {z : V} (hzC : z ∈ C) (hzD : z ∈ D) : D ⊆ C := by
  have hU := conn_union hC.2.2.1 hD hzC hzD
  have := hC.2.2.2 (C ∪ D) Set.subset_union_left (Set.union_subset hC.2.1 hDX) hU
  exact fun d hd => this (Or.inr hd)
theorem comp_reach {V : Type*} {G : SimpleGraph V} {X C : Set V} (hC : IsComponentOf G X C)
    {c z : V} (hcC : c ∈ C) (hcX : c ∈ X) (hzX : z ∈ X)
    (h : (G.induce X).Reachable ⟨c, hcX⟩ ⟨z, hzX⟩) : z ∈ C :=
  comp_absorb hC (rset_conn hcX) rset_sub hcC (mem_rset_self hcX) ⟨hcX, hzX, h⟩
theorem comp_exists {V : Type*} {G : SimpleGraph V} {X : Set V} {x : V} (hx : x ∈ X) :
    ∃ C, IsComponentOf G X C ∧ x ∈ C := by
  refine ⟨rset G X x, ⟨⟨x, mem_rset_self hx⟩, rset_sub, rset_conn hx, ?_⟩, mem_rset_self hx⟩
  intro D hCD hDX hD y hy
  exact ⟨hx, hDX hy, reach_mono hDX (hCD (mem_rset_self hx)) hy (hD x _ y hy)⟩
theorem comp_eq {V : Type*} {G : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf G X C)
    (hD : IsComponentOf G X D) {z : V} (hzC : z ∈ C) (hzD : z ∈ D) : D ⊆ C :=
  comp_absorb hC hD.2.2.1 hD.2.1 hzC hzD
theorem not_conn_split {V : Type*} {G : SimpleGraph V} {X X1 : Set V} {x y : V} (hx : x ∈ X)
    (hy : y ∈ X) (hx1 : x ∈ X1) (hy1 : y ∉ X1)
    (hno : ∀ a b, a ∈ X → b ∈ X → a ∈ X1 → b ∉ X1 → ¬ G.Adj a b) : ¬ IsConnectedSet G X := by
  intro hc
  apply hy1
  exact reach_inv (G := G) (X := X) (· ∈ X1) (fun a b ha hb hab ha1 => by
    by_contra hb1; exact hno a b ha hb ha1 hb1 hab) hx hy (hc x hx y hy) hx1
theorem seg_reach {V : Type*} {G : SimpleGraph V} {X : Set V} (p : List V)
    (hadj : ∀ i (h : i + 1 < p.length), G.Adj p[i] p[i + 1]) (lo : ℕ)
    (hX : ∀ i (h : i < p.length), lo ≤ i → p[i] ∈ X) (hlo : lo < p.length) :
    ∀ i (hi : i < p.length) (hli : lo ≤ i),
      (G.induce X).Reachable ⟨p[lo], hX lo hlo le_rfl⟩ ⟨p[i], hX i hi hli⟩ := by
  intro i hi hli
  induction i, hli using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ k hk ih =>
    exact (ih (by omega)).trans (reach_adj _ _ (hadj k hi))
theorem ip_adj {V : Type*} {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    ∀ i (h : i + 1 < p.length), G.Adj p[i] p[i + 1] := by
  intro i h
  have := (hp.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).mpr (Or.inl rfl)
  simpa using this
theorem ip_reach {V : Type*} {G : SimpleGraph V} {X : Set V} {p : List V}
    (hp : IsInducedPath G p) (hX : ∀ z ∈ p, z ∈ X) {a b : V} (ha : a ∈ p) (hb : b ∈ p) :
    (G.induce X).Reachable ⟨a, hX a ha⟩ ⟨b, hX b hb⟩ := by
  have hX' : ∀ i (h : i < p.length), 0 ≤ i → p[i] ∈ X := fun i h _ => hX _ (List.getElem_mem h)
  have hlen : 0 < p.length := List.length_pos_iff.mpr hp.1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  exact (seg_reach p (ip_adj hp) 0 hX' hlen i hi (Nat.zero_le _)).symm.trans
    (seg_reach p (ip_adj hp) 0 hX' hlen j hj (Nat.zero_le _))
theorem ip_conn {V : Type*} {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsConnectedSet G {z | z ∈ p} := by
  intro u hu v hv
  exact ip_reach (X := {z | z ∈ p}) hp (fun z hz => hz) hu hv
theorem deg3 {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (v : W) : ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  let nb : Finset W := Finset.univ.filter (fun x => J.Adj v x)
  by_cases h3 : 2 < nb.card
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  · exfalso
    have hcard : (insert v nb).card < (Finset.univ : Finset W).card := by
      have := Finset.card_insert_le v nb
      have h4 := hJ.1
      rw [Finset.card_univ]; omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rw [Finset.mem_insert, not_or] at hw
    have hconn := hJ.2 nb (by omega)
    have hvX : v ∈ ((↑nb : Set W)ᶜ) := by simp [nb]
    have hwX : w ∈ ((↑nb : Set W)ᶜ) := by simpa using hw.2
    have := reach_inv (G := J) (X := ((↑nb : Set W)ᶜ)) (· = v)
      (fun a b _ hb hab ha => by
        subst ha; exfalso; apply hb; simp [nb, hab]) hvX hwX (hconn.preconnected _ _) rfl
    exact hw.1 this
theorem conn_minus_one {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
    (hJ : IsThreeConn J) (q : W) {x y : W} (hx : x ≠ q) (hy : y ≠ q) :
    (J.induce ((↑({q} : Finset W) : Set W)ᶜ)).Reachable ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ :=
  (hJ.2 {q} (by simp)).preconnected _ _
end S86b
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86b
section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
theorem strip_eq (hSS : IsStripSystem J G S N) {u v x y : W} (huv : J.Adj u v) (hxy : J.Adj x y)
    {z : V} (h1 : z ∈ S u v) (h2 : z ∈ S x y) : s(u, v) = s(x, y) := by
  by_contra hne
  exact Set.disjoint_left.mp (hSS.2.1 u v x y huv hxy hne) h1 h2
theorem S_of_sym2 (hSS : IsStripSystem J G S N) {u v x y : W} (huv : J.Adj u v)
    (h : s(u, v) = s(x, y)) : S x y = S u v := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hSS.1 _ _ huv).symm
theorem NS_end (hSS : IsStripSystem J G S N) {u v w : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ S u v) (hzN : z ∈ N w) : w = u ∨ w = v := by
  obtain ⟨x, hwx, hzx⟩ := hSS.2.2.1 w z hzN
  have := strip_eq hSS hwx huv hzx hz
  rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
theorem Nuv_ne (hSS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) :
    ∃ z, z ∈ N u ∧ z ∈ S u v := by
  obtain ⟨R, hR, -⟩ := hSS.2.2.2.2.2.2
  obtain ⟨hr, -⟩ := hR u v huv
  obtain ⟨a, t, he⟩ := List.exists_cons_of_ne_nil hr.1.1
  have ha : a ∈ R u v := by rw [he]; exact List.mem_cons_self
  refine ⟨a, (hr.2.2.1 a ha).mpr (by rw [he]; rfl), hr.2.1 a ha⟩
theorem rung_pos {u v : W} {P : List V} (hP : IsRung G S N u v P) : 0 < P.length :=
  List.length_pos_iff.mpr hP.1.1
theorem rung_get_N {u v : W} {P : List V} (hP : IsRung G S N u v P) {i : ℕ} (hi : i < P.length)
    (h : P[i] ∈ N u) : i = 0 := by
  have h1 := (hP.2.2.1 P[i] (List.getElem_mem hi)).mp h
  have h0 : P.head? = some P[0] := by
    rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem (rung_pos hP)
  rw [h0, Option.some_inj] at h1
  exact ((hP.1.2.1.getElem_inj_iff).mp h1).symm
theorem rung_first_N {u v : W} {P : List V} (hP : IsRung G S N u v P) :
    P[0]'(rung_pos hP) ∈ N u := by
  apply (hP.2.2.1 _ (List.getElem_mem _)).mpr
  rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem (rung_pos hP)
theorem rung_last_N {u v : W} {P : List V} (hP : IsRung G S N u v P) :
    P[P.length - 1]'(by have := rung_pos hP; omega) ∈ N v := by
  apply (hP.2.2.2 _ (List.getElem_mem _)).mpr
  rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
end strip
theorem pick3 {W : Type*} {a b c p q : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a ≠ p ∧ a ≠ q) ∨ (b ≠ p ∧ b ≠ q) ∨ (c ≠ p ∧ c ≠ q) := by
  grind
theorem claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hSS : IsStripSystem J G S N) (F : Set V) (v : W)
    (hF : IsComponentOf G (ssVerts J S)ᶜ F) (hatt : attachments G F (ssVerts J S) ⊆ N v) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hsym := hSS.1
  have hNsub := hSS.2.2.1
  have hrung := hSS.2.2.2.1
  have hno5 := hSS.2.2.2.2.1
  have hadj6 := hSS.2.2.2.2.2.1
  obtain ⟨u1, u2, u3, hu1, hu2, hu3, h12, h13, h23⟩ := deg3 hJ v
  obtain ⟨a1, a2, a3, ha1, ha2, ha3, h1a, h1b, h1c⟩ := deg3 hJ u1
  obtain ⟨w, hw, hwv, hwu2⟩ : ∃ w, J.Adj u1 w ∧ w ≠ v ∧ w ≠ u2 := by
    rcases pick3 (p := v) (q := u2) h1a h1b h1c with h | h | h
    · exact ⟨a1, ha1, h⟩
    · exact ⟨a2, ha2, h⟩
    · exact ⟨a3, ha3, h⟩
  have hvu1 : v ≠ u1 := hu1.ne
  have hu1w : u1 ≠ w := hw.ne
  obtain ⟨n1, hn1N, hn1S⟩ := Nuv_ne hSS hw
  obtain ⟨n2, hn2N, hn2S⟩ := Nuv_ne hSS hu2
  have hFc : F ⊆ (ssVerts J S)ᶜ := hF.2.1
  have hss : ∀ x y, J.Adj x y → ∀ z ∈ S x y, z ∈ ssVerts J S :=
    fun x y h z hz => ⟨x, y, h, hz⟩
  have hNss : ∀ u, ∀ z ∈ N u, z ∈ ssVerts J S := fun u z hz => by
    obtain ⟨x, hx, hzx⟩ := hNsub u z hz
    exact hss u x hx z hzx
  have hFss : ∀ z ∈ F, z ∉ ssVerts J S := fun z hz => hFc hz
  have hn2u1 : n2 ∉ S v u1 := fun h => by
    have := strip_eq hSS hu2 hu1 hn2S h
    rcases Sym2.eq_iff.mp this with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h12 h'.symm
    · exact hvu1 h'
  have hn1Nv : n1 ∉ N v := fun h => by
    rcases NS_end hSS hw hn1S h with h' | h'
    · exact hvu1 h'
    · exact hwv h'.symm
  have hn1F : n1 ∉ F := fun h => hFss n1 h (hss _ _ hw _ hn1S)
  have hlastadj : ∀ l, l ∈ N u1 → l ∈ S v u1 → G.Adj n1 l := by
    intro l hlN hlS
    have hlS' : l ∈ S u1 v := by rw [← hsym v u1 hu1]; exact hlS
    exact (hadj6 u1 w v hw hu1.symm hwv n1 hn1S l hlS').mpr ⟨hn1N, hlN⟩
  let K : Set V := {z | z = n1 ∨ (z ∈ S v u1 ∧ z ∉ N v)}
  let Y : Set V := {z | z ∈ N v ∧ z ∈ S v u1}
  let X : Set V := {z | z ∈ N v ∧ z ∉ S v u1}
  let Rr : Set V := {z | z ∉ F ∧ z ∉ N v}
  have hn1K : n1 ∈ K := Or.inl rfl
  have hKN : ∀ z ∈ K, z ∉ N v := by
    rintro z (rfl | ⟨-, h⟩)
    · exact hn1Nv
    · exact h
  have hKss : ∀ z ∈ K, z ∈ ssVerts J S := by
    rintro z (rfl | ⟨h, -⟩)
    · exact hss _ _ hw _ hn1S
    · exact hss _ _ hu1 _ h
  have hrK : ∀ (P : List V), IsRung G S N v u1 P → ∀ i (hi : i < P.length), 1 ≤ i → P[i] ∈ K := by
    intro P hP i hi h1
    refine Or.inr ⟨hP.2.1 _ (List.getElem_mem hi), fun hN => ?_⟩
    have := rung_get_N hP hi hN
    omega
  have hKconn : IsConnectedSet G K := by
    have key : ∀ k (hk : k ∈ K), (G.induce K).Reachable ⟨k, hk⟩ ⟨n1, hn1K⟩ := by
      intro k hk
      rcases hk with rfl | ⟨hkS, hkN⟩
      · exact SimpleGraph.Reachable.refl _
      obtain ⟨P, hP, hkP⟩ := hrung v u1 hu1 k hkS
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hkP
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; exact absurd (rung_first_N hP) hkN
        · exact h0
      have hlen : 1 < P.length := by omega
      have hseg := seg_reach (X := K) P (ip_adj hP.1) 1 (hrK P hP) hlen
      have hlastK : P[P.length - 1] ∈ K := hrK P hP _ (by omega) (by omega)
      have r1 := hseg i hi hi1
      have r2 := hseg (P.length - 1) (by omega) (by omega)
      have r3 : (G.induce K).Reachable ⟨P[P.length - 1], hlastK⟩ ⟨n1, hn1K⟩ :=
        reach_adj _ _ (hlastadj _ (rung_last_N hP) (hP.2.1 _ (List.getElem_mem _))).symm
      exact r1.symm.trans (r2.trans r3)
    intro a ha b hb
    exact (key a ha).trans (key b hb).symm
  have hYK : ∀ y ∈ Y, ∃ k ∈ K, G.Adj y k := by
    rintro y ⟨hyN, hyS⟩
    obtain ⟨P, hP, hyP⟩ := hrung v u1 hu1 y hyS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyP
    have hi0 := rung_get_N hP hi hyN
    subst hi0
    by_cases hlen : 1 < P.length
    · exact ⟨P[1], hrK P hP 1 hlen le_rfl, ip_adj hP.1 0 hlen⟩
    · have hl1 : P.length = 1 := by have := rung_pos hP; omega
      have hlast := rung_last_N hP
      simp only [hl1] at hlast
      exact ⟨n1, hn1K, (hlastadj _ hlast hyS).symm⟩
  have hKY : Disjoint K Y := Set.disjoint_left.mpr fun z hzK hzY => hKN z hzK hzY.1
  have hKF : Disjoint K F := Set.disjoint_left.mpr fun z hzK hzF => hFss z hzF (hKss z hzK)
  have hYF : Disjoint Y F :=
    Set.disjoint_left.mpr fun z hzY hzF => hFss z hzF (hNss v z hzY.1)
  have hn2K : n2 ∉ K := by
    rintro (h | ⟨h, -⟩)
    · exact hn1Nv (h ▸ hn2N)
    · exact hn2u1 h
  have hbal : IsBalanced G K Y := by
    refine SPGT.Tools.lemma_2_6 G hG K Y hKY n2 hn2K (fun h => hn2u1 h.2) ?_ ?_
    · intro y hy
      exact (hadj6 v u2 u1 hu2 hu1 (Ne.symm h12) n2 hn2S y hy.2).mpr ⟨hn2N, hy.1⟩
    · intro k hk hadj
      rcases hk with rfl | ⟨hkS, hkN⟩
      · exact hno5 v u2 u1 w hu2 hw hvu1 hwv.symm (Ne.symm h12) hwu2.symm n2 hn2S _ hn1S hadj
      · exact hkN ((hadj6 v u2 u1 hu2 hu1 (Ne.symm h12) n2 hn2S k hkS).mp hadj).2
  have hbal2 : IsBalanced G F Y := by
    refine SPGT.Tools.lemma_2_7_1 G hG K Y F hKY hKF hYF hbal hKconn hYK ?_
    intro k hk f hf hadj
    exact hKN k hk (hatt ⟨hKss k hk, f, hf, hadj.symm⟩)
  refine SPGT.Tools.lemma_4_5 G hG X Y F Rr ⟨n2, hn2N, hn2u1⟩ ?_ hF.1 ⟨n1, hn1F, hn1Nv⟩ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ (Or.inr (Or.inr hbal2))
  · obtain ⟨z, hz1, hz2⟩ := Nuv_ne hSS hu1
    exact ⟨z, hz1, hz2⟩
  · apply Set.eq_univ_iff_forall.mpr
    intro z
    simp only [Set.mem_union, Set.mem_ofPred_eq, X, Y, Rr]
    tauto
  · exact Set.disjoint_left.mpr fun z hX hY => hX.2 hY.2
  · exact Set.disjoint_left.mpr fun z hX hF' => hFss z hF' (hNss v z hX.1)
  · exact Set.disjoint_left.mpr fun z hX hR => hR.2 hX.1
  · exact hYF
  · exact Set.disjoint_left.mpr fun z hY hR => hR.2 hY.1
  · exact Set.disjoint_left.mpr fun z hF' hR => hR.1 hF'
  · intro l hl r hr hadj
    by_cases hrs : r ∈ ssVerts J S
    · exact hr.2 (hatt ⟨hrs, l, hl, hadj⟩)
    · have hsub : ({l, r} : Set V) ⊆ (ssVerts J S)ᶜ := by
        intro z hz
        rcases hz with rfl | hz
        · exact hFc hl
        · have : z = r := hz
          subst this; exact hrs
      have := comp_absorb hF (conn_pair hadj) hsub hl (Set.mem_insert _ _)
      exact hr.1 (this (Set.mem_insert_of_mem _ rfl))
  · intro x hx y hy
    obtain ⟨t, hvt, hxt⟩ := hNsub v x hx.1
    have htu1 : t ≠ u1 := by
      rintro rfl; exact hx.2 hxt
    exact (hadj6 v t u1 hvt hu1 htu1 x hxt y hy.2).mpr ⟨hx.1, hy.1⟩
end S86b
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86b
section strip2
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
theorem edge_cases (hSS : IsStripSystem J G S N) {b1 b2 x y : W} (hb : J.Adj b1 b2)
    (hxy : J.Adj x y) (hne : s(x, y) ≠ s(b1, b2)) {a c : V} (ha : a ∈ S b1 b2) (hc : c ∈ S x y)
    (hadj : G.Adj a c) : (a ∈ N b1 ∧ c ∈ N b1) ∨ (a ∈ N b2 ∧ c ∈ N b2) := by
  have hsym := hSS.1
  have hno5 := hSS.2.2.2.2.1
  have hadj6 := hSS.2.2.2.2.2.1
  have ha' : a ∈ S b2 b1 := by rw [← hsym b1 b2 hb]; exact ha
  have hc' : c ∈ S y x := by rw [← hsym x y hxy]; exact hc
  by_cases hx1 : x = b1
  · subst hx1
    have hy2 : b2 ≠ y := fun h => hne (by rw [h])
    exact Or.inl ((hadj6 x b2 y hb hxy hy2 a ha c hc).mp hadj)
  by_cases hx2 : x = b2
  · subst hx2
    have hy1 : b1 ≠ y := fun h => hne (by rw [← h, Sym2.eq_swap])
    exact Or.inr ((hadj6 x b1 y hb.symm hxy hy1 a ha' c hc).mp hadj)
  by_cases hy1 : y = b1
  · subst hy1
    exact Or.inl ((hadj6 y b2 x hb hxy.symm (Ne.symm hx2) a ha c hc').mp hadj)
  by_cases hy2 : y = b2
  · subst hy2
    exact Or.inr ((hadj6 y b1 x hb.symm hxy.symm (Ne.symm hx1) a ha' c hc').mp hadj)
  exact absurd hadj (hno5 b1 b2 x y hb hxy (Ne.symm hx1) (Ne.symm hy1) (Ne.symm hx2)
    (Ne.symm hy2) a ha c hc)
theorem two_in_N (hSS : IsStripSystem J G S N) [Fintype W] [DecidableEq W] (hJ : IsThreeConn J)
    {p q : W} (hpq : J.Adj p q) :
    ∃ z z', z ≠ z' ∧ z ∈ N p ∧ z ∉ S p q ∧ z' ∈ N p ∧ z' ∉ S p q := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := deg3 hJ p
  have key : ∀ t t', J.Adj p t → J.Adj p t' → t ≠ t' → t ≠ q → t' ≠ q →
      ∃ z z', z ≠ z' ∧ z ∈ N p ∧ z ∉ S p q ∧ z' ∈ N p ∧ z' ∉ S p q := by
    intro t t' ht ht' htt' htq ht'q
    obtain ⟨z, hzN, hzS⟩ := Nuv_ne hSS ht
    obtain ⟨z', hzN', hzS'⟩ := Nuv_ne hSS ht'
    have hnot : ∀ s, J.Adj p s → s ≠ q → ∀ w ∈ S p s, w ∉ S p q := by
      intro s hs hsq w hw hw'
      rcases Sym2.eq_iff.mp (strip_eq hSS hs hpq hw hw') with ⟨-, h⟩ | ⟨h, -⟩
      · exact hsq h
      · exact hpq.ne h
    refine ⟨z, z', fun h => ?_, hzN, hnot t ht htq z hzS, hzN', hnot t' ht' ht'q z' hzS'⟩
    subst h
    rcases Sym2.eq_iff.mp (strip_eq hSS ht ht' hzS hzS') with ⟨-, h⟩ | ⟨h, -⟩
    · exact htt' h
    · exact ht'.ne h
  have : (a ≠ q ∧ b ≠ q) ∨ (a ≠ q ∧ c ≠ q) ∨ (b ≠ q ∧ c ≠ q) := by grind
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key a b ha hb hab h1 h2
  · exact key a c ha hc hac h1 h2
  · exact key b c hb hc hbc h1 h2
theorem reachB (hSS : IsStripSystem J G S N) [Fintype W] [DecidableEq W] (hJ : IsThreeConn J)
    {p q : W} (hpq : J.Adj p q) (B : Set V)
    (hB : ∀ x y, J.Adj x y → s(x, y) ≠ s(p, q) → S x y ⊆ B) :
    ∀ x y, J.Adj x y → s(x, y) ≠ s(p, q) → ∀ c (hc : c ∈ S x y) (hcB : c ∈ B),
      ∃ z, z ∈ N p ∧ z ∉ S p q ∧ ∃ hz : z ∈ B, (G.induce B).Reachable ⟨c, hcB⟩ ⟨z, hz⟩ := by
  have hsym := hSS.1
  have hrung := hSS.2.2.2.1
  have hadj6 := hSS.2.2.2.2.2.1
  let Good : W → Prop := fun t => ∀ x, J.Adj t x → s(t, x) ≠ s(p, q) → ∀ c, c ∈ N t → c ∈ S t x →
    ∀ hcB : c ∈ B, ∃ z, z ∈ N p ∧ z ∉ S p q ∧ ∃ hz : z ∈ B, (G.induce B).Reachable ⟨c, hcB⟩ ⟨z, hz⟩
  have hGp : Good p := by
    intro x hx hne c hcN hcS hcB
    refine ⟨c, hcN, fun h => hne (strip_eq hSS hx hpq hcS h), hcB, SimpleGraph.Reachable.refl _⟩
  have hne_of : ∀ t t', t ≠ q → t' ≠ q → s(t, t') ≠ s(p, q) := by
    intro t t' ht ht' h
    rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨h', -⟩
    · exact ht' h'
    · exact ht h'
  have step : ∀ t t', t ≠ q → t' ≠ q → J.Adj t t' → Good t → Good t' := by
    intro t t' htq ht'q htt hGt x hx hne c hcN hcS hcB
    have hett : s(t', t) ≠ s(p, q) := hne_of t' t ht'q htq
    obtain ⟨y, hyN, hyS, hyB, hcy⟩ : ∃ y, y ∈ N t' ∧ y ∈ S t' t ∧ ∃ hyB : y ∈ B,
        (G.induce B).Reachable ⟨c, hcB⟩ ⟨y, hyB⟩ := by
      by_cases hxt : x = t
      · subst hxt; exact ⟨c, hcN, hcS, hcB, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨y, hyN, hyS⟩ := Nuv_ne hSS htt.symm
        have hyB := hB t' t htt.symm hett hyS
        exact ⟨y, hyN, hyS, hyB, reach_adj _ _
          ((hadj6 t' x t hx htt.symm hxt c hcS y hyS).mpr ⟨hcN, hyN⟩)⟩
    obtain ⟨P, hP, hyP⟩ := hrung t' t htt.symm y hyS
    have hlen := rung_pos hP
    have hlN := rung_last_N hP
    have hlS : P[P.length - 1] ∈ S t' t := hP.2.1 _ (List.getElem_mem _)
    have hlS' : P[P.length - 1] ∈ S t t' := by rw [hsym t t' htt]; exact hlS
    have hPB : ∀ z ∈ P, z ∈ B := fun z hz => hB t' t htt.symm hett (hP.2.1 z hz)
    have r1 := ip_reach (X := B) hP.1 hPB hyP (List.getElem_mem (show P.length - 1 < P.length by omega))
    obtain ⟨z, hzN, hzS, hzB, r2⟩ := hGt t' htt (hne_of t t' htq ht'q) _ hlN hlS' (hPB _ (List.getElem_mem _))
    exact ⟨z, hzN, hzS, hzB, hcy.trans (r1.trans r2)⟩
  have hall : ∀ t, t ≠ q → Good t := by
    intro t ht
    have hpX : p ∈ ((↑({q} : Finset W) : Set W)ᶜ) := by simpa using hpq.ne
    have htX : t ∈ ((↑({q} : Finset W) : Set W)ᶜ) := by simpa using ht
    exact reach_inv (G := J) (X := ((↑({q} : Finset W) : Set W)ᶜ)) Good
      (fun a b ha hb hab hGa => step a b (by simpa using ha) (by simpa using hb) hab hGa)
      hpX htX ((hJ.2 {q} (by simp)).preconnected _ _) hGp
  intro x y hxy hne c hc hcB
  obtain ⟨t, t', htt, htq, hct, hne'⟩ : ∃ t t', J.Adj t t' ∧ t ≠ q ∧ c ∈ S t t' ∧
      s(t, t') ≠ s(p, q) := by
    by_cases hxq : x = q
    · have hyq : y ≠ q := fun h => hxy.ne (hxq.trans h.symm)
      refine ⟨y, x, hxy.symm, hyq, by rw [← hsym x y hxy]; exact hc, ?_⟩
      rw [Sym2.eq_swap]; exact hne
    · exact ⟨x, y, hxy, hxq, hc, hne⟩
  obtain ⟨P, hP, hcP⟩ := hrung t t' htt c hct
  have hPB : ∀ z ∈ P, z ∈ B := fun z hz => hB t t' htt hne' (hP.2.1 z hz)
  have r1 := ip_reach (X := B) hP.1 hPB hcP (List.getElem_mem (rung_pos hP))
  obtain ⟨z, hzN, hzS, hzB, r2⟩ := hall t htq t' htt hne' _ (rung_first_N hP)
    (hP.2.1 _ (List.getElem_mem _)) (hPB _ (List.getElem_mem _))
  exact ⟨z, hzN, hzS, hzB, r1.trans r2⟩
end strip2
theorem uniq_path {V : Type*} {G : SimpleGraph V} {p Q : List V} (hp : IsInducedPath G p)
    (hQ : IsInducedPath G Q) (hsub : ∀ z ∈ Q, z ∈ p) (hh : Q.head? = p.head?)
    (hl : Q.getLast? = p.getLast?) : Q = p := by
  have hpl : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hQl : 0 < Q.length := List.length_pos_iff.mpr hQ.1
  have key : ∀ i, ∀ hi : i < Q.length, ∃ hip : i < p.length, Q[i] = p[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · refine ⟨hpl, ?_⟩
        rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem hQl,
          List.getElem?_eq_getElem hpl, Option.some_inj] at hh
        exact hh
      · obtain ⟨hip, heq⟩ := ih i (by omega) (by omega)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem hi))
        have hadj := ip_adj hQ i hi
        rw [heq, ← hjeq] at hadj
        have := (hp.2.2 ⟨i, hip⟩ ⟨j, hj⟩).mp (by simpa using hadj)
        simp only at this
        rcases this with h | h
        · subst h; exact ⟨hj, hjeq.symm⟩
        · exfalso
          obtain ⟨hip', heq'⟩ := ih j (by omega) (by omega)
          have : Q[i + 1] = Q[j] := by rw [← hjeq, heq']
          have := (hQ.2.1.getElem_inj_iff).mp this
          omega
  obtain ⟨hle, hlast⟩ := key (Q.length - 1) (by omega)
  have hlp : p.getLast? = some p[p.length - 1] := by
    rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  have hlQ : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  rw [hlp, hlQ, Option.some_inj, hlast] at hl
  have hidx := (hp.2.1.getElem_inj_iff).mp hl
  have hlen : Q.length = p.length := by omega
  apply List.ext_getElem hlen
  intro n h1 h2
  exact (key n h1).2
theorem list_single {V : Type*} {l : List V} {a : V} (hnd : l.Nodup) (hne : l ≠ [])
    (h : ∀ z ∈ l, z = a) : l = [a] := by
  rcases l with _ | ⟨x, t⟩
  · exact absurd rfl hne
  · have hx := h x List.mem_cons_self
    subst hx
    rcases t with _ | ⟨y, t'⟩
    · rfl
    · exfalso
      have hy := h y (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hy
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
end S86b
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86b
def Aset {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (S : W → W → Set V) (b1 b2 : W) :
    Set V :=
  {z | z ∈ S b1 b2 ∨ ∃ F, IsComponentOf G (ssVerts J S)ᶜ F ∧ z ∈ F ∧
    ∃ a ∈ attachments G F (ssVerts J S), a ∈ S b1 b2}
theorem mem_Aset {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
    {b1 b2 : W} {z : V} : z ∈ Aset J G S b1 b2 ↔ (z ∈ S b1 b2 ∨ ∃ F, IsComponentOf G (ssVerts J S)ᶜ F ∧
      z ∈ F ∧ ∃ a ∈ attachments G F (ssVerts J S), a ∈ S b1 b2) := Iff.rfl
theorem head_eq {V : Type*} {Q : List V} (h : 0 < Q.length) : Q.head? = some Q[0] := by
  rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem h
theorem last_eq {V : Type*} {Q : List V} (h : 0 < Q.length) :
    Q.getLast? = some (Q[Q.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
section fin
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
theorem memZ (hSS : IsStripSystem J G S N) {w : W} {z : V} (h : z ∈ N w) : z ∈ ssVerts J S := by
  obtain ⟨v, hv, hz⟩ := hSS.2.2.1 w z h
  exact ⟨w, v, hv, hz⟩
theorem notA_of_Z {b1 b2 : W} {z : V} (hz : z ∈ ssVerts J S) (hzS : z ∉ S b1 b2) :
    z ∉ Aset J G S b1 b2 := by
  intro h
  rcases mem_Aset.mp h with h | ⟨F, hF, hzF, -⟩
  · exact hzS h
  · exact hF.2.1 hzF hz
theorem B_strip (hSS : IsStripSystem J G S N) {b1 b2 : W} (hb : J.Adj b1 b2) :
    ∀ x y, J.Adj x y → s(x, y) ≠ s(b1, b2) → S x y ⊆ (Aset J G S b1 b2)ᶜ := by
  intro x y hxy hne z hz
  exact notA_of_Z ⟨x, y, hxy, hz⟩ (fun h => hne (strip_eq hSS hxy hb hz h))
theorem rung_eq {u v : W} {Q p : List V} (hQ : IsRung G S N u v Q) (hp : IsInducedPath G p)
    (hsub : ∀ z ∈ Q, z ∈ p) (hh : ∀ z, z ∈ N u → z ∈ S u v → p.head? = some z)
    (hl : ∀ z, z ∈ N v → z ∈ S u v → p.getLast? = some z) : Q = p := by
  have hpos := rung_pos hQ
  apply uniq_path hp hQ.1 hsub
  · rw [hh _ (rung_first_N hQ) (hQ.2.1 _ (List.getElem_mem _))]; exact head_eq hpos
  · rw [hl _ (rung_last_N hQ) (hQ.2.1 _ (List.getElem_mem _))]; exact last_eq hpos
variable (hatt : ∀ F, IsComponentOf G (ssVerts J S)ᶜ F → ∃ u v, J.Adj u v ∧
  attachments G F (ssVerts J S) ⊆ S u v ∧ (attachments G F (ssVerts J S)).Nonempty)
include hatt
theorem adjAB (hSS : IsStripSystem J G S N) {b1 b2 : W} (hb : J.Adj b1 b2) {a b : V}
    (ha : a ∈ Aset J G S b1 b2) (hbA : b ∉ Aset J G S b1 b2) :
    G.Adj a b ↔ ((a ∈ N b1 ∧ a ∈ S b1 b2) ∧ (b ∈ N b1 ∧ b ∉ S b1 b2)) ∨
      ((a ∈ N b2 ∧ a ∈ S b1 b2) ∧ (b ∈ N b2 ∧ b ∉ S b1 b2)) := by
  constructor
  · intro hab
    have hbS : b ∉ S b1 b2 := fun h => hbA (mem_Aset.mpr (Or.inl h))
    by_cases hbZ : b ∈ ssVerts J S
    · rcases mem_Aset.mp ha with haS | ⟨F, hF, haF, a0, ha0att, ha0S⟩
      · obtain ⟨x, y, hxy, hbxy⟩ := hbZ
        have hne : s(x, y) ≠ s(b1, b2) := fun h => hbS (by rw [S_of_sym2 hSS hxy h]; exact hbxy)
        rcases edge_cases hSS hb hxy hne haS hbxy hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨h1, haS⟩, h2, hbS⟩
        · exact Or.inr ⟨⟨h1, haS⟩, h2, hbS⟩
      · exfalso
        obtain ⟨u, v, huv, hsub, -⟩ := hatt F hF
        have hbatt : b ∈ attachments G F (ssVerts J S) := ⟨hbZ, a, haF, hab⟩
        have h1 := strip_eq hSS hb huv ha0S (hsub ha0att)
        apply hbS; rw [← S_of_sym2 hSS hb h1]; exact hsub hbatt
    · exfalso
      rcases mem_Aset.mp ha with haS | ⟨F', hF', haF', hrest⟩
      · obtain ⟨F, hF, hbF⟩ := comp_exists (G := G) (X := (ssVerts J S)ᶜ) hbZ
        exact hbA (mem_Aset.mpr (Or.inr ⟨F, hF, hbF, a, ⟨⟨b1, b2, hb, haS⟩, b, hbF, hab.symm⟩, haS⟩))
      · have hsub : ({a, b} : Set V) ⊆ (ssVerts J S)ᶜ := by
          intro z hz
          rcases hz with rfl | hz
          · exact hF'.2.1 haF'
          · rw [Set.mem_singleton_iff] at hz; subst hz; exact hbZ
        have hbF' : b ∈ F' := comp_absorb hF' (conn_pair hab) hsub haF' (by simp) (by simp)
        exact hbA (mem_Aset.mpr (Or.inr ⟨F', hF', hbF', hrest⟩))
  · rintro (⟨⟨h1, haS⟩, hbN, hbS⟩ | ⟨⟨h1, haS⟩, hbN, hbS⟩)
    · obtain ⟨w, hw, hbw⟩ := hSS.2.2.1 b1 b hbN
      have hw2 : b2 ≠ w := fun h => hbS (by rw [h]; exact hbw)
      exact (hSS.2.2.2.2.2.1 b1 b2 w hb hw hw2 a haS b hbw).mpr ⟨h1, hbN⟩
    · obtain ⟨w, hw, hbw⟩ := hSS.2.2.1 b2 b hbN
      have hw1 : b1 ≠ w := fun h => hbS (by rw [hSS.1 b1 b2 hb, h]; exact hbw)
      have haS' : a ∈ S b2 b1 := by rw [← hSS.1 b1 b2 hb]; exact haS
      exact (hSS.2.2.2.2.2.1 b2 b1 w hb.symm hw hw1 a haS' b hbw).mpr ⟨h1, hbN⟩
omit hatt in
theorem Acomp (hSS : IsStripSystem J G S N) {b1 b2 : W} (hb : J.Adj b1 b2) {C : Set V}
    (hC : IsComponentOf G (Aset J G S b1 b2) C) :
    (∃ z ∈ C, z ∈ N b1 ∧ z ∈ S b1 b2) ∧ (∃ z ∈ C, z ∈ N b2 ∧ z ∈ S b1 b2) := by
  obtain ⟨P, hP, hPC⟩ : ∃ P, IsRung G S N b1 b2 P ∧ ∀ z ∈ P, z ∈ C := by
    obtain ⟨c, hc⟩ := hC.1
    rcases mem_Aset.mp (hC.2.1 hc) with hcS | ⟨F, hF, hcF, a0, ⟨ha0Z, f, hfF, hfa⟩, ha0S⟩
    · obtain ⟨P, hP, hcP⟩ := hSS.2.2.2.1 b1 b2 hb c hcS
      refine ⟨P, hP, fun z hz => comp_absorb hC (ip_conn hP.1) ?_ hc hcP hz⟩
      intro z hz; exact mem_Aset.mpr (Or.inl (hP.2.1 z hz))
    · obtain ⟨P, hP, ha0P⟩ := hSS.2.2.2.1 b1 b2 hb a0 ha0S
      have hD := conn_join hF.2.2.1 (ip_conn hP.1) hfF ha0P hfa
      have hsub : F ∪ {z | z ∈ P} ⊆ Aset J G S b1 b2 := by
        rintro z (hz | hz)
        · exact mem_Aset.mpr (Or.inr ⟨F, hF, hz, a0, ⟨ha0Z, f, hfF, hfa⟩, ha0S⟩)
        · exact mem_Aset.mpr (Or.inl (hP.2.1 z hz))
      exact ⟨P, hP, fun z hz => comp_absorb hC hD hsub hc (Or.inl hcF) (Or.inr hz)⟩
  exact ⟨⟨_, hPC _ (List.getElem_mem _), rung_first_N hP, hP.2.1 _ (List.getElem_mem _)⟩,
    ⟨_, hPC _ (List.getElem_mem _), rung_last_N hP, hP.2.1 _ (List.getElem_mem _)⟩⟩
theorem Bcomp [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hSS : IsStripSystem J G S N)
    {b1 b2 : W} (hb : J.Adj b1 b2) {C : Set V}
    (hC : IsComponentOf G (Aset J G S b1 b2)ᶜ C) :
    (∃ z ∈ C, z ∈ N b1 ∧ z ∉ S b1 b2) ∧ (∃ z ∈ C, z ∈ N b2 ∧ z ∉ S b1 b2) := by
  obtain ⟨c, hcC⟩ := hC.1
  have hcB : c ∈ (Aset J G S b1 b2)ᶜ := hC.2.1 hcC
  obtain ⟨x, y, hxy, hne, d, hd, hdB, r0⟩ : ∃ x y, J.Adj x y ∧ s(x, y) ≠ s(b1, b2) ∧
      ∃ d ∈ S x y, ∃ hdB : d ∈ (Aset J G S b1 b2)ᶜ,
        (G.induce (Aset J G S b1 b2)ᶜ).Reachable ⟨c, hcB⟩ ⟨d, hdB⟩ := by
    by_cases hcZ : c ∈ ssVerts J S
    · obtain ⟨x, y, hxy, hcxy⟩ := hcZ
      refine ⟨x, y, hxy, fun h => hcB (mem_Aset.mpr (Or.inl (by rw [S_of_sym2 hSS hxy h]; exact hcxy))),
        c, hcxy, hcB, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨F, hF, hcF⟩ := comp_exists (G := G) (X := (ssVerts J S)ᶜ) hcZ
      obtain ⟨u, v, huv, hsub, a0, ha0⟩ := hatt F hF
      obtain ⟨ha0Z, f, hfF, hfa⟩ := ha0
      have hne : s(u, v) ≠ s(b1, b2) := fun h => hcB (mem_Aset.mpr (Or.inr ⟨F, hF, hcF, a0,
        ⟨ha0Z, f, hfF, hfa⟩, by rw [S_of_sym2 hSS huv h]; exact hsub ⟨ha0Z, f, hfF, hfa⟩⟩))
      have hFB : F ⊆ (Aset J G S b1 b2)ᶜ := by
        intro z hzF hzA
        rcases mem_Aset.mp hzA with hzS | ⟨F', hF', hzF', hrest⟩
        · exact hF.2.1 hzF ⟨b1, b2, hb, hzS⟩
        · have : F ⊆ F' := comp_eq hF' hF hzF' hzF
          exact hcB (mem_Aset.mpr (Or.inr ⟨F', hF', this hcF, hrest⟩))
      have ha0B : a0 ∈ (Aset J G S b1 b2)ᶜ := B_strip hSS hb u v huv hne (hsub ⟨ha0Z, f, hfF, hfa⟩)
      refine ⟨u, v, huv, hne, a0, hsub ⟨ha0Z, f, hfF, hfa⟩, ha0B, ?_⟩
      have r1 := reach_mono hFB hcF hfF (hF.2.2.1 c hcF f hfF)
      exact r1.trans (reach_adj (hFB hfF) ha0B hfa)
  constructor
  · obtain ⟨z, hzN, hzS, hzB, r⟩ :=
      reachB hSS hJ hb _ (B_strip hSS hb) x y hxy hne d hd hdB
    exact ⟨z, comp_reach hC hcC hcB hzB (r0.trans r), hzN, hzS⟩
  · have hB' : ∀ x y, J.Adj x y → s(x, y) ≠ s(b2, b1) → S x y ⊆ (Aset J G S b1 b2)ᶜ := by
      intro x y hxy hne'
      exact B_strip hSS hb x y hxy (by rw [Sym2.eq_swap (a := b1)]; exact hne')
    obtain ⟨z, hzN, hzS, hzB, r⟩ :=
      reachB hSS hJ hb.symm _ hB' x y hxy (by rw [Sym2.eq_swap (a := b2)]; exact hne) d hd hdB
    refine ⟨z, comp_reach hC hcC hcB hzB (r0.trans r), hzN, fun h => hzS ?_⟩
    rw [← hSS.1 b1 b2 hb]; exact h
end fin
end S86b
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86b
theorem final {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hSS : IsStripSystem J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hatt : ∀ F, IsComponentOf G (ssVerts J S)ᶜ F → ∃ u v, J.Adj u v ∧
      attachments G F (ssVerts J S) ⊆ S u v ∧ (attachments G F (ssVerts J S)).Nonempty)
    (b1 b2 : W) (hb : J.Adj b1 b2)
    (H : (∃ P, IsRung G S N b1 b2 P ∧ P ≠ R b1 b2) ∨
      (∃ F, IsComponentOf G (ssVerts J S)ᶜ F ∧ ∃ a0 ∈ attachments G F (ssVerts J S), a0 ∈ S b1 b2)) :
    (¬ IsK33App J R ∧ IsProperTwoJoin G) ∨ AdmitsBalancedSkewPartition G := by
  have hsym := hSS.1
  obtain ⟨z1, z1', hz1ne, hz1N, hz1S, hz1N', hz1S'⟩ := two_in_N hSS hJ hb
  obtain ⟨z2, z2', -, hz2N, hz2S, -, -⟩ := two_in_N hSS hJ hb.symm
  have hz2S0 : z2 ∉ S b1 b2 := fun h => hz2S (by rw [← hsym b1 b2 hb]; exact h)
  have hR0 := (hR b1 b2 hb).1
  have hBA : ∀ w z, z ∈ N w → z ∉ S b1 b2 → z ∉ Aset J G S b1 b2 :=
    fun w z h1 h2 => notA_of_Z (memZ hSS h1) h2
  by_cases hdis : ∀ a, a ∈ N b1 → a ∈ N b2 → a ∉ S b1 b2
  · left
    constructor
    · rintro ⟨-, hlen⟩
      have h1 := hlen b1 b2 hb
      revert hR0 h1
      generalize R b1 b2 = P
      intro hR0 h1
      obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp h1
      exact hdis r ((hR0.2.2.1 r (by simp)).mpr (by simp)) ((hR0.2.2.2 r (by simp)).mpr (by simp))
        (hR0.2.1 r (by simp))
    · refine ⟨Aset J G S b1 b2, (Aset J G S b1 b2)ᶜ, {z | z ∈ N b1 ∧ z ∈ S b1 b2},
        {z | z ∈ N b2 ∧ z ∈ S b1 b2}, {z | z ∈ N b1 ∧ z ∉ S b1 b2}, {z | z ∈ N b2 ∧ z ∉ S b1 b2},
        disjoint_compl_right, Set.union_compl_self _,
        ⟨_, rung_first_N hR0, hR0.2.1 _ (List.getElem_mem _)⟩,
        ⟨_, rung_last_N hR0, hR0.2.1 _ (List.getElem_mem _)⟩,
        ⟨z1, hz1N, hz1S⟩, ⟨z2, hz2N, hz2S0⟩,
        Set.disjoint_left.mpr fun a h1 h2 => hdis a h1.1 h2.1 h1.2, ?_,
        fun z h => mem_Aset.mpr (Or.inl h.2), fun z h => mem_Aset.mpr (Or.inl h.2),
        fun z h => hBA b1 z h.1 h.2, fun z h => hBA b2 z h.1 h.2,
        fun u hu v hv => adjAB hatt hSS hb hu hv, ?_, ?_, ?_, ?_⟩
      · refine Set.disjoint_left.mpr fun z h1 h2 => ?_
        obtain ⟨w, hw, hzw⟩ := hSS.2.2.1 b1 z h1.1
        rcases NS_end hSS hw hzw h2.1 with h | h
        · exact hb.ne h.symm
        · exact h1.2 (by rw [h]; exact hzw)
      · intro C hC
        obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := Acomp hSS hb hC
        exact ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩
      · intro C hC
        obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := Bcomp hatt hJ hSS hb hC
        exact ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩
      · intro p a b hA1 hA2 hp hpX hph hpl
        exfalso
        have hin : ∀ z, z ∈ Aset J G S b1 b2 → z ∈ p := by
          intro z hz
          have : z ∈ {v | v ∈ p} := by rw [hpX]; exact hz
          exact this
        have key : ∀ Q, IsRung G S N b1 b2 Q → Q = p := by
          intro Q hQ
          refine rung_eq hQ hp (fun z hz => hin z (mem_Aset.mpr (Or.inl (hQ.2.1 z hz)))) ?_ ?_
          · intro z h1 h2
            have : z ∈ ({a} : Set V) := by rw [← hA1]; exact ⟨h1, h2⟩
            rw [Set.mem_singleton_iff.mp this]; exact hph
          · intro z h1 h2
            have : z ∈ ({b} : Set V) := by rw [← hA2]; exact ⟨h1, h2⟩
            rw [Set.mem_singleton_iff.mp this]; exact hpl
        rcases H with ⟨P, hP, hne⟩ | ⟨F, hF, a0, ha0, ha0S⟩
        · exact hne ((key P hP).trans (key _ hR0).symm)
        · obtain ⟨-, f, hfF, -⟩ := id ha0
          have hfp := hin f (mem_Aset.mpr (Or.inr ⟨F, hF, hfF, a0, ha0, ha0S⟩))
          obtain ⟨Q, hQ, -⟩ := hSS.2.2.2.1 b1 b2 hb a0 ha0S
          rw [← key Q hQ] at hfp
          exact hF.2.1 hfF ⟨b1, b2, hb, hQ.2.1 f hfp⟩
      · intro p a b hB1 _ _ _ _ _
        exfalso
        have e1 : z1 ∈ ({a} : Set V) := by rw [← hB1]; exact ⟨hz1N, hz1S⟩
        have e2 : z1' ∈ ({a} : Set V) := by rw [← hB1]; exact ⟨hz1N', hz1S'⟩
        exact hz1ne ((Set.mem_singleton_iff.mp e1).trans (Set.mem_singleton_iff.mp e2).symm)
  · right
    push Not at hdis
    obtain ⟨a, ha1, ha2, haS⟩ := hdis
    have haA : a ∈ Aset J G S b1 b2 := mem_Aset.mpr (Or.inl haS)
    have hcomp : ∀ b, b ∉ Aset J G S b1 b2 →
        ((b ∈ N b1 ∧ b ∉ S b1 b2) ∨ (b ∈ N b2 ∧ b ∉ S b1 b2)) → G.Adj a b := by
      intro b hbA h
      refine (adjAB hatt hSS hb haA hbA).mpr ?_
      rcases h with h | h
      · exact Or.inl ⟨⟨ha1, haS⟩, h⟩
      · exact Or.inr ⟨⟨ha2, haS⟩, h⟩
    obtain ⟨a', ha'A, ha'ne⟩ : ∃ a', a' ∈ Aset J G S b1 b2 ∧ a' ≠ a := by
      rcases H with ⟨P, hP, hne⟩ | ⟨F, hF, a0, ⟨-, f, hfF, hfa⟩, ha0S⟩
      · by_contra hcon
        push Not at hcon
        have hall : ∀ Q, IsRung G S N b1 b2 Q → Q = [a] := fun Q hQ =>
          list_single hQ.1.2.1 hQ.1.1 fun z hz => hcon z (mem_Aset.mpr (Or.inl (hQ.2.1 z hz)))
        exact hne ((hall P hP).trans (hall _ hR0).symm)
      · refine ⟨f, mem_Aset.mpr (Or.inr ⟨F, hF, hfF, a0, ?_, ha0S⟩), ?_⟩
        · exact ⟨⟨b1, b2, hb, ha0S⟩, f, hfF, hfa⟩
        · rintro rfl; exact hF.2.1 hfF ⟨b1, b2, hb, haS⟩
    obtain ⟨c, hcA, hc1, hc2⟩ : ∃ c, c ∉ Aset J G S b1 b2 ∧ ¬ (c ∈ N b1 ∧ c ∉ S b1 b2) ∧
        ¬ (c ∈ N b2 ∧ c ∉ S b1 b2) := by
      obtain ⟨x1, x2, x3, h1, h2, h3, h12, h13, h23⟩ := deg3 hJ b1
      obtain ⟨c1, hc1, hc1a, hc1b⟩ : ∃ c1, J.Adj b1 c1 ∧ c1 ≠ b1 ∧ c1 ≠ b2 := by
        rcases pick3 (p := b1) (q := b2) h12 h13 h23 with h | h | h
        · exact ⟨x1, h1, h⟩
        · exact ⟨x2, h2, h⟩
        · exact ⟨x3, h3, h⟩
      obtain ⟨y1, y2, y3, g1, g2, g3, g12, g13, g23⟩ := deg3 hJ c1
      obtain ⟨c2, hc2, hc2a, hc2b⟩ : ∃ c2, J.Adj c1 c2 ∧ c2 ≠ b1 ∧ c2 ≠ b2 := by
        rcases pick3 (p := b1) (q := b2) g12 g13 g23 with h | h | h
        · exact ⟨y1, g1, h⟩
        · exact ⟨y2, g2, h⟩
        · exact ⟨y3, g3, h⟩
      obtain ⟨z, -, hzS⟩ := Nuv_ne hSS hc2
      have hne : s(c1, c2) ≠ s(b1, b2) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
        · exact hc1a h'
        · exact hc1b h'
      refine ⟨z, B_strip hSS hb c1 c2 hc2 hne hzS, fun h => ?_, fun h => ?_⟩
      · rcases NS_end hSS hc2 hzS h.1 with h' | h'
        · exact hc1a h'.symm
        · exact hc2a h'.symm
      · rcases NS_end hSS hc2 hzS h.1 with h' | h'
        · exact hc1b h'.symm
        · exact hc2b h'.symm
    have hz1A : z1 ∉ Aset J G S b1 b2 := hBA b1 z1 hz1N hz1S
    refine SPGT.Tools.lemma_4_1 G hG
      {z | (z ∉ Aset J G S b1 b2 ∧ ¬ (z ∈ N b1 ∧ z ∉ S b1 b2) ∧ ¬ (z ∈ N b2 ∧ z ∉ S b1 b2)) ∨
        (z ∈ Aset J G S b1 b2 ∧ z ≠ a)}
      {z | (z ∈ N b1 ∧ z ∉ S b1 b2) ∨ (z ∈ N b2 ∧ z ∉ S b1 b2) ∨ z = a}
      ⟨?_, ?_, ?_, ?_⟩ (Or.inr ⟨a, ?_⟩)
    · refine Set.disjoint_left.mpr fun z h1 h2 => ?_
      rcases h1 with ⟨hzA, n1, n2⟩ | ⟨hzA, hza⟩
      · rcases h2 with h | h | rfl
        · exact n1 h
        · exact n2 h
        · exact hzA haA
      · rcases h2 with h | h | rfl
        · exact hBA b1 z h.1 h.2 hzA
        · exact hBA b2 z h.1 h.2 hzA
        · exact hza rfl
    · refine Set.eq_univ_of_forall fun z => ?_
      by_cases h1 : z ∈ N b1 ∧ z ∉ S b1 b2
      · exact Or.inr (Or.inl h1)
      by_cases h2 : z ∈ N b2 ∧ z ∉ S b1 b2
      · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : z = a
      · exact Or.inr (Or.inr (Or.inr h3))
      by_cases hzA : z ∈ Aset J G S b1 b2
      · exact Or.inl (Or.inr ⟨hzA, h3⟩)
      · exact Or.inl (Or.inl ⟨hzA, h1, h2⟩)
    · refine not_conn_split (X1 := Aset J G S b1 b2) (x := a') (y := c) (Or.inr ⟨ha'A, ha'ne⟩)
        (Or.inl ⟨hcA, hc1, hc2⟩) ha'A hcA ?_
      intro u w hu hw huA hwA huw
      rcases hw with ⟨-, n1, n2⟩ | ⟨h, -⟩
      · rcases (adjAB hatt hSS hb huA hwA).mp huw with ⟨-, h⟩ | ⟨-, h⟩
        · exact n1 h
        · exact n2 h
      · exact hwA h
    · have hz1a : z1 ≠ a := fun h => hz1A (h ▸ haA)
      refine not_conn_split (X1 := {a}) (x := a) (y := z1) (Or.inr (Or.inr rfl))
        (Or.inl ⟨hz1N, hz1S⟩) rfl hz1a ?_
      intro u w hu hw hua hwa huw
      rw [Set.mem_singleton_iff] at hua hwa
      subst hua
      rw [SimpleGraph.compl_adj] at huw
      rcases hw with h | h | h
      · exact huw.2 (hcomp w (hBA b1 w h.1 h.2) (Or.inl h))
      · exact huw.2 (hcomp w (hBA b2 w h.1 h.2) (Or.inr h))
      · exact hwa h
    · refine ⟨Set.singleton_nonempty a, Set.singleton_subset_iff.mpr (Or.inr (Or.inr rfl)),
        conn_single _ a, fun D hD hDP hDc => ?_⟩
      intro d hd
      have haD : a ∈ D := hD (Set.mem_singleton a)
      refine Set.mem_singleton_iff.mpr (reach_inv (G := Gᶜ) (X := D) (fun x => x = a) ?_ haD hd
        (hDc a haD d hd) rfl)
      intro u w hu hw huw hua
      subst hua
      by_contra hwa
      rw [SimpleGraph.compl_adj] at huw
      rcases hDP hw with h | h | h
      · exact huw.2 (hcomp w (hBA b1 w h.1 h.2) (Or.inl h))
      · exact huw.2 (hcomp w (hBA b2 w h.1 h.2) (Or.inr h))
      · exact hwa h
end S86b
open S86b in
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G)
    (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (hnoM : ∀ y, ¬ IsMajor J G S N y)
    (hloc : ∀ F : Set V, IsConnectedSet G F → (∀ f ∈ F, f ∉ ssVerts J S) →
      IsLocal J S N (attachments G F (ssVerts J S))) :
    (∀ x, x ∈ appVerts J R) ∨ (¬ IsK33App J R ∧ IsProperTwoJoin G) ∨
      AdmitsBalancedSkewPartition G := by
  classical
  have hSS := hmax.1
  by_cases hc2 : ∃ F v, IsComponentOf G (ssVerts J S)ᶜ F ∧ attachments G F (ssVerts J S) ⊆ N v
  · obtain ⟨F, v, hF, hv⟩ := hc2
    exact Or.inr (Or.inr (claim2 G hG J hJ S N hSS F v hF hv))
  have hatt : ∀ F, IsComponentOf G (ssVerts J S)ᶜ F → ∃ u v, J.Adj u v ∧
      attachments G F (ssVerts J S) ⊆ S u v ∧ (attachments G F (ssVerts J S)).Nonempty := by
    intro F hF
    rcases hloc F hF.2.2.1 (fun f hf => hF.2.1 hf) with ⟨v, hv⟩ | ⟨u, v, huv, hsub⟩
    · exact absurd ⟨F, v, hF, hv⟩ hc2
    · refine ⟨u, v, huv, hsub, ?_⟩
      rw [Set.nonempty_iff_ne_empty]
      intro he
      exact hc2 ⟨F, u, hF, by rw [he]; exact Set.empty_subset _⟩
  by_cases hfin : (∀ x, x ∈ ssVerts J S) ∧
      ∀ u v (_ : J.Adj u v) P, IsRung G S N u v P → P = R u v
  · left
    intro x
    obtain ⟨u, v, huv, hx⟩ := hfin.1 x
    obtain ⟨P, hP, hxP⟩ := hSS.2.2.2.1 u v huv x hx
    rw [hfin.2 u v huv P hP] at hxP
    exact ⟨u, v, huv, hxP⟩
  · obtain ⟨b1, b2, hb, H⟩ : ∃ b1 b2, J.Adj b1 b2 ∧
        ((∃ P, IsRung G S N b1 b2 P ∧ P ≠ R b1 b2) ∨
        (∃ F, IsComponentOf G (ssVerts J S)ᶜ F ∧
          ∃ a0 ∈ attachments G F (ssVerts J S), a0 ∈ S b1 b2)) := by
      by_cases hall : ∀ x, x ∈ ssVerts J S
      · have h : ¬ ∀ u v (_ : J.Adj u v) P, IsRung G S N u v P → P = R u v :=
          fun h => hfin ⟨hall, h⟩
        push Not at h
        obtain ⟨u, v, huv, P, hP, hne⟩ := h
        exact ⟨u, v, huv, Or.inl ⟨P, hP, hne⟩⟩
      · push Not at hall
        obtain ⟨x, hx⟩ := hall
        obtain ⟨F, hF, -⟩ := comp_exists (G := G) (X := (ssVerts J S)ᶜ) hx
        obtain ⟨u, v, huv, hsub, a0, ha0⟩ := hatt F hF
        exact ⟨u, v, huv, Or.inr ⟨F, hF, a0, ha0, hsub ha0⟩⟩
    exact Or.inr (final G hG J hJ S N hSS R hR hatt b1 b2 hb H)
