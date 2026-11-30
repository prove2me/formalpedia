-- Prove2me | solution 1 for SPGT.S9D.knot_nonmajor_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:12:37.145334+00:00
-- url     : https://prove2.me/submissions/c671474d-ddf6-4b56-8402-0463107b2bc9

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_7e.hex_93.Def_SPGT_S9D_KnotOutcome4b
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_fd.hex_d2.Def_SPGT_S9D
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Theorems.hex_b8.hex_61.Thm_SPGT_S58_crst_5_8_single
import Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
import Theorems.hex_a5.hex_2d.Thm_SPGT_S9D_knot_appearance
import Theorems.hex_b0.hex_19.Thm_SPGT_S9D_outcome1_enlargement_K4
import Theorems.hex_0f.hex_84.Thm_SPGT_Tools_isBerge_compl
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
namespace SPGT.S9H
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (x : V) : IsInducedPath G [x] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_singleton] at hi hj
  have : i.val = 0 := by omega
  have : j.val = 0 := by omega
  simp [List.get_eq_getElem, *]
theorem ip_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem pat_rev {G : SimpleGraph V} {p q : List V} (h : KnotPattern G p q) :
    KnotPattern G p.reverse q.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at ha hx
  rw [List.getLast?_reverse] at hb hy
  obtain ⟨h1, h2⟩ := h b a y x hb ha hy hx
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · have := h1 u (List.mem_reverse.mp hu); exact ⟨this.2, this.1⟩
  · have := h2 w (List.mem_reverse.mp hw); exact ⟨this.2, this.1⟩
theorem pat_compl {G : SimpleGraph V} {P Q : List V} (h : KnotPattern G P Q)
    (hd : ∀ v ∈ P, v ∉ Q) : KnotPattern Gᶜ Q P.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at hx
  rw [List.getLast?_reverse] at hy
  obtain ⟨h1, h2⟩ := h y x a b hy hx ha hb
  have hxP : x ∈ P := List.mem_of_getLast? hx
  have hyP : y ∈ P := List.mem_of_mem_head? hy
  have haQ : a ∈ Q := List.mem_of_mem_head? ha
  have hbQ : b ∈ Q := List.mem_of_getLast? hb
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · have hux : u ≠ x := fun e => hd x hxP (e ▸ hu)
    rw [SimpleGraph.compl_adj, ← (h2 u hu).2, G.adj_comm]; tauto
  · have huy : u ≠ y := fun e => hd y hyP (e ▸ hu)
    rw [SimpleGraph.compl_adj, ← (h2 u hu).1, G.adj_comm]; tauto
  · rw [List.mem_reverse] at hw
    have haw : a ≠ w := fun e => hd w hw (e ▸ haQ)
    rw [SimpleGraph.compl_adj, ← (h1 w hw).1, G.adj_comm]; tauto
  · rw [List.mem_reverse] at hw
    have hbw : b ≠ w := fun e => hd w hw (e ▸ hbQ)
    rw [SimpleGraph.compl_adj, ← (h1 w hw).2, G.adj_comm]; tauto
theorem knot_compl {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨i3, i4, by rw [compl_compl]; exact ip_rev i1, by rw [compl_compl]; exact ip_rev i2,
    ?_, ?_, ?_, l3, l4, by simpa using l1, by simpa using l2, ?_, ?_,
    pat_compl k1 (fun v hv => (d1 v hv).2.1), pat_compl k3 (fun v hv => (d2 v hv).1),
    pat_compl k2 (fun v hv => (d1 v hv).2.2), ?_⟩
  · intro v hv
    simp only [List.mem_reverse]
    exact ⟨d3 v hv, fun h => (d1 v h).2.1 hv, fun h => (d2 v h).1 hv⟩
  · intro v hv
    simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).2.2 hv, fun h => (d2 v h).2 hv⟩
  · intro v hv
    simp only [List.mem_reverse] at hv ⊢
    exact (d1 v hv).1
  · intro u hu v hv h
    rw [SimpleGraph.compl_adj] at h
    exact h.2 (e2 u hu v hv)
  · intro u hu v hv
    rw [List.mem_reverse] at hu hv
    rw [SimpleGraph.compl_adj]
    exact ⟨fun e => (d1 u hu).1 (e ▸ hv), e1 u hu v hv⟩
  · have := pat_rev (pat_compl k4 (fun v hv => by
      rw [List.mem_reverse]; exact (d2 v hv).2))
    simpa using this
theorem knot_swap {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot G P₂.reverse P₁ Q₂ Q₁.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨ip_rev i2, i1, i4, ip_rev i3, ?_, ?_, ?_, by simpa using l2, l1, l4, by simpa using l3,
    ?_, ?_, ?_, pat_rev k3, k2, by simpa using k1⟩
  · intro v hv; rw [List.mem_reverse] at hv; simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).1 hv, (d2 v hv).2, (d2 v hv).1⟩
  · intro v hv; simp only [List.mem_reverse]; exact ⟨(d1 v hv).2.2, (d1 v hv).2.1⟩
  · intro v hv; rw [List.mem_reverse]; exact fun h => d3 v h hv
  · intro u hu v hv; rw [List.mem_reverse] at hu; exact fun h => e1 v hv u hu h.symm
  · intro u hu v hv; rw [List.mem_reverse] at hv; exact (e2 v hv u hu).symm
  · simpa using pat_rev k4
theorem fin4 (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  revert u; decide
theorem head_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.head? = some x := by
  cases Q with | nil => exact absurd rfl h | cons a _ => exact ⟨a, rfl⟩
theorem last_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.getLast? = some x :=
  ⟨Q.getLast h, List.getLast?_eq_some_getLast h⟩
theorem ends_ne {Q : List V} (hnd : Q.Nodup) (hl : 2 ≤ Q.length) {x y : V} (hx : Q.head? = some x)
    (hy : Q.getLast? = some y) : x ≠ y := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  intro e
  have := (hnd.getElem_inj_iff (i := 0) (j := Q.length - 1) (hi := by omega) (hj := by omega)).mp
    (by rw [Option.some.inj hx, Option.some.inj hy, e])
  omega
theorem NS_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) {u v : Fin 4} (huv : u ≠ v) (z : V) :
    z ∈ SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u ∩ SPGT.appS R u v ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨⟨w, huw, hw⟩, hz⟩
    by_cases hwv : w = v
    · subst hwv; exact hw
    · exfalso
      refine hR.2.1 u w u v huw ((SimpleGraph.top_adj u v).mpr huv) ?_ z (List.mem_of_mem_head? hw) hz
      intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
      · exact hwv e
      · exact huv e
  · intro h
    exact ⟨⟨v, (SimpleGraph.top_adj u v).mpr huv, h⟩, List.mem_of_mem_head? h⟩
theorem sat_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) (X : Set V) :
    SPGT.Saturates (⊤ : SimpleGraph (Fin 4)) (SPGT.appS R) (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R) X ↔
      ∀ u, (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u \ X).Subsingleton := by
  constructor
  · intro hs u y ⟨⟨v, huv, hv⟩, hyX⟩ z ⟨⟨w, huw, hw⟩, hzX⟩
    have hvw : v = w := hs u v w huv huw
      (fun hsub => hyX (hsub ((NS_iff hR huv y).mpr hv)))
      (fun hsub => hzX (hsub ((NS_iff hR huw z).mpr hw)))
    subst hvw
    rw [hv] at hw; exact Option.some.inj hw
  · intro hs u v w huv huw hv hw
    rw [Set.not_subset] at hv hw
    obtain ⟨y, hy, hyX⟩ := hv
    obtain ⟨z, hz, hzX⟩ := hw
    have hy' := (NS_iff hR huv y).mp hy
    have hz' := (NS_iff hR huw z).mp hz
    have hyz : y = z := hs u (Set.mem_sdiff_of_mem hy.1 hyX) (Set.mem_sdiff_of_mem hz.1 hzX)
    subst hyz
    by_contra hvw
    refine hR.2.1 u v u w huv huw ?_ y (List.mem_of_mem_head? hy') (List.mem_of_mem_head? hz')
    intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
    · exact hvw e
    · exact (SimpleGraph.top_adj u w).mp huw e
theorem sub3_conv {X : Set V} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (({a, b, c} : Set V) \ X).Subsingleton) :
    (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
  all_goals first
    | tauto
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hb)) hab
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hc)) hac
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) hb) (Set.mem_sdiff_of_mem (by simp) hc)) hbc
theorem triLoc {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (p q q' r r' : V) (T : Set V) (hTK : T ⊆ knotVerts P₁ P₂ Q₁ Q₂)
    (hT : ∀ v ∈ T, v = p ∨ v = q ∨ v = q') (hp : p ∈ P₁ ∨ p ∈ P₂) (hq : q ∈ Q₁) (hq' : q' ∈ Q₂)
    (hr : r ∈ Q₁) (hrq : r ≠ q) (hr' : r' ∈ Q₂) (hr'q' : r' ≠ q')
    (hpq : G.Adj p q) (hpq' : G.Adj p q') : IsLocalForKnot G P₁ P₂ Q₁ Q₂ T := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, -⟩ := hK
  have pQ1 : p ∉ Q₁ := by rcases hp with h | h; exacts [(d1 p h).2.1, (d2 p h).1]
  have pQ2 : p ∉ Q₂ := by rcases hp with h | h; exacts [(d1 p h).2.2, (d2 p h).2]
  have qP1 : q ∉ P₁ := fun h => (d1 q h).2.1 hq
  have qP2 : q ∉ P₂ := fun h => (d2 q h).1 hq
  have q'P1 : q' ∉ P₁ := fun h => (d1 q' h).2.2 hq'
  have q'P2 : q' ∉ P₂ := fun h => (d2 q' h).2 hq'
  refine ⟨hTK, ?_, ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · right; intro v hv hvT
      rcases hT v hvT with rfl | rfl | rfl
      · exact (d1 v hp).1 hv
      · exact qP2 hv
      · exact q'P2 hv
    · left; intro v hv hvT
      rcases hT v hvT with rfl | rfl | rfl
      · exact (d1 v hv).1 hp
      · exact qP1 hv
      · exact q'P1 hv
  · intro h
    rcases hT r (h r hr) with e | e | e
    · exact pQ1 (e ▸ hr)
    · exact hrq e
    · exact d3 r hr (e ▸ hq')
  · intro h
    rcases hT r' (h r' hr') with e | e | e
    · exact pQ2 (e ▸ hr')
    · exact d3 q hq (e ▸ hr')
    · exact hr'q' e
  · intro u hu w hw huP hwQ
    have hu' : u = p := by
      rcases hT u hu with e | e | e
      · exact e
      · subst e; rcases huP with h | h; exacts [absurd h qP1, absurd h qP2]
      · subst e; rcases huP with h | h; exacts [absurd h q'P1, absurd h q'P2]
    subst hu'
    rcases hT w hw with e | e | e
    · subst e; rcases hwQ with h | h; exacts [absurd h pQ1, absurd h pQ2]
    · exact e ▸ hpq
    · exact e ▸ hpq'
theorem rungLoc {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (L : List V) (T : Set V) (hTK : T ⊆ knotVerts P₁ P₂ Q₁ Q₂) (hT : ∀ v ∈ T, v ∈ L)
    (hL : (∀ z ∈ L, z ∈ P₁) ∨ (∀ z ∈ L, z ∈ P₂) ∨ (∃ q, L = [q] ∧ (q ∈ Q₁ ∨ q ∈ Q₂))) :
    IsLocalForKnot G P₁ P₂ Q₁ Q₂ T := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, -⟩ := hK
  obtain ⟨x, hx⟩ := head_some i3.1
  obtain ⟨y, hy⟩ := last_some i3.1
  obtain ⟨x', hx'⟩ := head_some i4.1
  obtain ⟨y', hy'⟩ := last_some i4.1
  have xQ := List.mem_of_mem_head? hx
  have yQ := List.mem_of_getLast? hy
  have x'Q := List.mem_of_mem_head? hx'
  have y'Q := List.mem_of_getLast? hy'
  have hxy := ends_ne i3.2.1 l3 hx hy
  have hxy' := ends_ne i4.2.1 l4 hx' hy'
  rcases hL with hL | hL | ⟨q, rfl, hq⟩
  · refine ⟨hTK, Or.inr fun v hv hvT => (d1 v (hL v (hT v hvT))).1 hv,
      fun h => (d1 x (hL x (hT x (h x xQ)))).2.1 xQ,
      fun h => (d1 x' (hL x' (hT x' (h x' x'Q)))).2.2 x'Q, ?_⟩
    intro u hu w hw _ hwQ
    rcases hwQ with h | h
    · exact absurd h (d1 w (hL w (hT w hw))).2.1
    · exact absurd h (d1 w (hL w (hT w hw))).2.2
  · refine ⟨hTK, Or.inl fun v hv hvT => (d1 v hv).1 (hL v (hT v hvT)),
      fun h => (d2 x (hL x (hT x (h x xQ)))).1 xQ,
      fun h => (d2 x' (hL x' (hT x' (h x' x'Q)))).2 x'Q, ?_⟩
    intro u hu w hw _ hwQ
    rcases hwQ with h | h
    · exact absurd h (d2 w (hL w (hT w hw))).1
    · exact absurd h (d2 w (hL w (hT w hw))).2
  · have hTq : ∀ v ∈ T, v = q := fun v hv => by simpa using hT v hv
    have qP1 : q ∉ P₁ := fun h => by rcases hq with h' | h'; exacts [(d1 q h).2.1 h', (d1 q h).2.2 h']
    have qP2 : q ∉ P₂ := fun h => by rcases hq with h' | h'; exacts [(d2 q h).1 h', (d2 q h).2 h']
    refine ⟨hTK, Or.inl fun v hv hvT => qP1 (hTq v hvT ▸ hv), fun h => ?_, fun h => ?_, ?_⟩
    · exact hxy ((hTq x (h x xQ)).trans (hTq y (h y yQ)).symm)
    · exact hxy' ((hTq x' (h x' x'Q)).trans (hTq y' (h y' y'Q)).symm)
    · intro u hu w hw huP _
      rw [hTq u hu] at huP
      rcases huP with h | h; exacts [absurd h qP1, absurd h qP2]
theorem rungClass (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) (u w : Fin 4) (h : u ≠ w) :
    (∀ z ∈ SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w, z ∈ P₁) ∨
    (∀ z ∈ SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w, z ∈ P₂) ∨
    (∃ q, SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w = [q] ∧ (q ∈ [x₁, y₁] ∨ q ∈ [x₂, y₂])) := by
  rcases fin4 u with rfl | rfl | rfl | rfl <;> rcases fin4 w with rfl | rfl | rfl | rfl <;>
    simp [SPGT.S9D.knotR] at h ⊢
theorem locTransfer {G : SimpleGraph V} {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : V}
    (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂])
    (ha₁ : P₁.head? = some a₁) (hb₁ : P₁.getLast? = some b₁)
    (ha₂ : P₂.head? = some a₂) (hb₂ : P₂.getLast? = some b₂)
    (hN0 : SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 0 = {a₁, x₁, x₂})
    (hN1 : SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 1 = {b₁, y₁, y₂})
    (hN2 : SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 2 = {x₁, y₂, a₂})
    (hN3 : SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 3 = {x₂, y₁, b₂})
    (T : Set V) (hTK : T ⊆ knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂])
    (hloc : SPGT.IsLocal (⊤ : SimpleGraph (Fin 4)) (SPGT.appS (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (SPGT.S9D.knotR P₁ P₂ [x₁, y₁] [x₂, y₂])) T) :
    IsLocalForKnot G P₁ P₂ [x₁, y₁] [x₂, y₂] T := by
  have hK' := hK
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK'
  have a₁P : a₁ ∈ P₁ := List.mem_of_mem_head? ha₁
  have b₁P : b₁ ∈ P₁ := List.mem_of_getLast? hb₁
  have a₂P : a₂ ∈ P₂ := List.mem_of_mem_head? ha₂
  have b₂P : b₂ ∈ P₂ := List.mem_of_getLast? hb₂
  have x1Q : x₁ ∈ [x₁, y₁] := by simp
  have y1Q : y₁ ∈ [x₁, y₁] := by simp
  have x2Q : x₂ ∈ [x₂, y₂] := by simp
  have y2Q : y₂ ∈ [x₂, y₂] := by simp
  have hxy1 : x₁ ≠ y₁ := ends_ne i3.2.1 l3 rfl rfl
  have hxy2 : x₂ ≠ y₂ := ends_ne i4.2.1 l4 rfl rfl
  rcases hloc with ⟨v, hv⟩ | ⟨u, w, huw, hs⟩
  · rcases fin4 v with rfl | rfl | rfl | rfl
    · rw [hN0] at hv
      exact triLoc hK a₁ x₁ x₂ y₁ y₂ _ hTK (fun z hz => by simpa using hv hz) (Or.inl a₁P)
        x1Q x2Q y1Q hxy1.symm y2Q hxy2.symm
        (by have := ((k1 a₁ b₁ x₁ y₁ ha₁ hb₁ rfl rfl).2 x₁ x1Q).1; tauto)
        (by have := ((k2 a₁ b₁ x₂ y₂ ha₁ hb₁ rfl rfl).2 x₂ x2Q).1; tauto)
    · rw [hN1] at hv
      exact triLoc hK b₁ y₁ y₂ x₁ x₂ _ hTK (fun z hz => by simpa using hv hz) (Or.inl b₁P)
        y1Q y2Q x1Q hxy1 x2Q hxy2
        (by have := ((k1 a₁ b₁ x₁ y₁ ha₁ hb₁ rfl rfl).2 y₁ y1Q).2; tauto)
        (by have := ((k2 a₁ b₁ x₂ y₂ ha₁ hb₁ rfl rfl).2 y₂ y2Q).2; tauto)
    · rw [hN2] at hv
      exact triLoc hK a₂ x₁ y₂ y₁ x₂ _ hTK (fun z hz => by have := hv hz; simp at this; tauto)
        (Or.inr a₂P) x1Q y2Q y1Q hxy1.symm x2Q hxy2
        (by have := ((k3 a₂ b₂ x₁ y₁ ha₂ hb₂ rfl rfl).2 x₁ x1Q).1; tauto)
        (by have := ((k4 a₂ b₂ y₂ x₂ ha₂ hb₂ rfl rfl).2 y₂ (by simp)).1; tauto)
    · rw [hN3] at hv
      exact triLoc hK b₂ y₁ x₂ x₁ y₂ _ hTK (fun z hz => by have := hv hz; simp at this; tauto)
        (Or.inr b₂P) y1Q x2Q x1Q hxy1 y2Q hxy2.symm
        (by have := ((k3 a₂ b₂ x₁ y₁ ha₂ hb₂ rfl rfl).2 y₁ y1Q).2; tauto)
        (by have := ((k4 a₂ b₂ y₂ x₂ ha₂ hb₂ rfl rfl).2 x₂ (by simp)).2; tauto)
  · exact rungLoc hK _ _ hTK (fun z hz => hs hz)
      (rungClass P₁ P₂ x₁ y₁ x₂ y₂ u w ((SimpleGraph.top_adj u w).mp huw))
theorem len2 {L : List V} (h : L.length = 2) : ∃ a b, L = [a, b] := by
  match L, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩
theorem mono3 {X Y : Set V} {a b c : V} (ha : a ∈ X → a ∈ Y) (hb : b ∈ X → b ∈ Y)
    (hc : c ∈ X → c ∈ Y) (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X)) :
    (a ∈ Y ∧ b ∈ Y) ∨ (a ∈ Y ∧ c ∈ Y) ∨ (b ∈ Y ∧ c ∈ Y) := by tauto
theorem locCongr {H : SimpleGraph V} {A B C D C' D' : List V} {T T' : Set V}
    (h : IsLocalForKnot H A B C D T) (hC : ∀ v, v ∈ C ↔ v ∈ C') (hD : ∀ v, v ∈ D ↔ v ∈ D')
    (hT : ∀ v, v ∈ T' → v ∈ T) (hT' : T' ⊆ knotVerts A B C' D') :
    IsLocalForKnot H A B C' D' T' := by
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  refine ⟨hT', ?_, ?_, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · exact Or.inl fun v hv hvT => h2 v hv (hT v hvT)
    · exact Or.inr fun v hv hvT => h2 v hv (hT v hvT)
  · exact fun hall => h3 fun v hv => hT v (hall v ((hC v).mp hv))
  · exact fun hall => h4 fun v hv => hT v (hall v ((hD v).mp hv))
  · intro u hu w hw huP hwQ
    refine h5 u (hT u hu) w (hT w hw) huP ?_
    rcases hwQ with h | h
    · exact Or.inl ((hC w).mpr h)
    · exact Or.inr ((hD w).mpr h)
theorem L4b {G : SimpleGraph V} {a₁ b₁ a₂ b₂ x₁ : V} {C D : List V} {F : Set V}
    (hK : IsKnot G [a₁, b₁] [a₂, b₂] C D) (hx : C.head? = some x₁) {f : V} (hfF : f ∈ F)
    (h1 : ¬ G.Adj f b₁) (h2 : ¬ G.Adj f b₂)
    (hall : ∀ v, (v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ C ∨ v ∈ D) → v ≠ x₁ → ¬ G.Adj f v →
      v = b₁ ∨ v = b₂ ∨ v ∈ C)
    (hex : ∃ v ∈ C, v ≠ x₁ ∧ ¬ G.Adj f v) :
    SPGT.S9D.KnotOutcome4b G [a₁, b₁] [a₂, b₂] C D F := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  obtain ⟨y₁, hy⟩ := last_some i3.1
  have p1 := (k1 a₁ b₁ x₁ y₁ rfl rfl hx hy).1
  have p3 := (k3 a₂ b₂ x₁ y₁ rfl rfl hx hy).1
  have xC : x₁ ∈ C := List.mem_of_mem_head? hx
  have hab1 : a₁ ≠ b₁ := by have := i1.2.1; simpa using this
  have hab2 : a₂ ≠ b₂ := by have := i2.2.1; simpa using this
  have ha1x : G.Adj a₁ x₁ := ((p1 a₁ (by simp)).1).mpr rfl
  have hb1x : ¬ G.Adj b₁ x₁ := fun h => hab1 ((p1 b₁ (by simp)).1.mp h).symm
  have ha2x : G.Adj a₂ x₁ := ((p3 a₂ (by simp)).1).mpr rfl
  have hb2x : ¬ G.Adj b₂ x₁ := fun h => hab2 ((p3 b₂ (by simp)).1.mp h).symm
  have a1m : a₁ ∈ [a₁, b₁] := by simp
  have b1m : b₁ ∈ [a₁, b₁] := by simp
  have a2m : a₂ ∈ [a₂, b₂] := by simp
  have b2m : b₂ ∈ [a₂, b₂] := by simp
  refine ⟨x₁, hx, f, hfF, ?_, hex⟩
  intro w hw
  rcases hw with hw | hw | hw
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl
    · refine iff_of_true ?_ ha1x.symm
      by_contra hc
      rcases hall w (Or.inl a1m) (fun e => (d1 w a1m).2.1 (e ▸ xC)) hc with e | e | e
      · exact hab1 e
      · exact (d1 w a1m).1 (e ▸ b2m)
      · exact (d1 w a1m).2.1 e
    · exact iff_of_false h1 (fun h => hb1x h.symm)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl
    · refine iff_of_true ?_ ha2x.symm
      by_contra hc
      rcases hall w (Or.inr (Or.inl a2m)) (fun e => (d2 w a2m).1 (e ▸ xC)) hc with e | e | e
      · exact (d1 b₁ b1m).1 (e ▸ a2m)
      · exact hab2 e
      · exact (d2 w a2m).1 e
    · exact iff_of_false h2 (fun h => hb2x h.symm)
  · refine iff_of_true ?_ (e2 x₁ xC w hw)
    by_contra hc
    rcases hall w (Or.inr (Or.inr (Or.inr hw))) (fun e => d3 x₁ xC (e ▸ hw)) hc with e | e | e
    · exact (d1 b₁ b1m).2.2 (e ▸ hw)
    · exact (d2 b₂ b2m).2 (e ▸ hw)
    · exact d3 w e hw
theorem L2 {G : SimpleGraph V} {a₁ b₁ a₂ b₂ y₁ y₂ : V} {C D : List V} {F : Set V}
    (hK : IsKnot G [a₁, b₁] [a₂, b₂] C D) (hy1 : C.getLast? = some y₁) (hy2 : D.getLast? = some y₂)
    {f : V} (hfF : f ∈ F)
    (h1 : ¬ G.Adj f y₁) (h2 : ¬ G.Adj f a₂) (h3 : ¬ G.Adj f y₂) (h4 : ¬ G.Adj f b₂)
    (hall : ∀ v, (v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ C ∨ v ∈ D) → ¬ G.Adj f v →
      v = y₁ ∨ v = a₁ ∨ v = a₂ ∨ v = b₂ ∨ v = y₂) :
    KnotOutcome2 G [a₁, b₁] [a₂, b₂] C D F := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  obtain ⟨x₁, hx1⟩ := head_some i3.1
  obtain ⟨x₂, hx2⟩ := head_some i4.1
  have q1 := (k1 a₁ b₁ x₁ y₁ rfl rfl hx1 hy1).2
  have q2 := (k2 a₁ b₁ x₂ y₂ rfl rfl hx2 hy2).2
  have y1C : y₁ ∈ C := List.mem_of_getLast? hy1
  have y2D : y₂ ∈ D := List.mem_of_getLast? hy2
  have hab1 : a₁ ≠ b₁ := by have := i1.2.1; simpa using this
  have a1m : a₁ ∈ [a₁, b₁] := by simp
  have b1m : b₁ ∈ [a₁, b₁] := by simp
  have a2m : a₂ ∈ [a₂, b₂] := by simp
  have b2m : b₂ ∈ [a₂, b₂] := by simp
  refine ⟨[f], a₁, f, f, rfl, ip_single G f, by simp [hfF], rfl, rfl, ?_, ?_,
    ⟨b₁, b1m, hab1.symm, ?_⟩, ?_⟩
  · intro w hw
    rcases hw with hw | hw | hw
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl
      · exact iff_of_false h2 (e1 a₁ a1m _ a2m)
      · exact iff_of_false h4 (e1 a₁ a1m _ b2m)
    · by_cases hwy : w = y₁
      · subst hwy; exact iff_of_false h1 (fun h => ((q1 w hw).1.mpr rfl) h)
      · have ha : G.Adj a₁ w := by by_contra hc; exact hwy ((q1 w hw).1.mp hc)
        refine iff_of_true ?_ ha
        by_contra hc
        rcases hall w (Or.inr (Or.inr (Or.inl hw))) hc with e | e | e | e | e
        · exact hwy e
        · exact (d1 a₁ a1m).2.1 (e ▸ hw)
        · exact (d2 a₂ a2m).1 (e ▸ hw)
        · exact (d2 b₂ b2m).1 (e ▸ hw)
        · exact d3 w hw (e ▸ y2D)
    · by_cases hwy : w = y₂
      · subst hwy; exact iff_of_false h3 (fun h => ((q2 w hw).1.mpr rfl) h)
      · have ha : G.Adj a₁ w := by by_contra hc; exact hwy ((q2 w hw).1.mp hc)
        refine iff_of_true ?_ ha
        by_contra hc
        rcases hall w (Or.inr (Or.inr (Or.inr hw))) hc with e | e | e | e | e
        · exact d3 y₁ y1C (e ▸ hw)
        · exact (d1 a₁ a1m).2.2 (e ▸ hw)
        · exact (d2 a₂ a2m).2 (e ▸ hw)
        · exact (d2 b₂ b2m).2 (e ▸ hw)
        · exact hwy e
  · intro v hv hvf; simp at hv; exact absurd hv hvf
  · by_contra hc
    rcases hall b₁ (Or.inl b1m) hc with e | e | e | e | e
    · exact (d1 b₁ b1m).2.1 (e ▸ y1C)
    · exact hab1 e.symm
    · exact (d1 b₁ b1m).1 (e ▸ a2m)
    · exact (d1 b₁ b1m).1 (e ▸ b2m)
    · exact (d1 b₁ b1m).2.2 (e ▸ y2D)
  · intro v hv hvf; simp at hv; exact absurd hv hvf
theorem caseLong {H : SimpleGraph V} {N1 N2 AV : Set V} {L : List V} {r₁ r₂ f : V}
    (hr₁ : L.head? = some r₁) (hr₂ : L.getLast? = some r₂) (hnd : L.Nodup) (hl : 2 ≤ L.length)
    (hev : Even L.length)
    (hcase : ((∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∃ x ∈ L, x ≠ r₁ ∧ H.Adj f x) ∧
              ∀ z ∈ [f], ∀ x ∈ AV, x ≠ r₁ → H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ L)) ∨
           ((∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∀ x ∈ N2, x ≠ r₂ → H.Adj f x) ∧
              (∀ z ∈ [f], ∀ x ∈ AV, H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ N2)) ∧
              [f].length % 2 = L.length % 2) ∨
           (f = f ∧ (∀ x, x ∈ N1 ∨ x ∈ N2 → x ≠ r₁ → x ≠ r₂ → H.Adj f x) ∧
              (∀ x ∈ AV, H.Adj f x → x ∈ N1 ∨ x ∈ N2 ∨ x ∈ L) ∧
              Even (L.length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∀ x ∈ N2, x ≠ r₂ → H.Adj f x) ∧
              (∀ z ∈ [f], ∀ x ∈ AV, x ≠ r₁ → H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ N2)) ∧
              Even ([f].length - 1))) :
    (∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧ (∃ x ∈ L, x ≠ r₁ ∧ H.Adj f x) ∧
      (∀ x ∈ AV, x ≠ r₁ → H.Adj f x → x ∈ N1 ∨ x ∈ L) := by
  rcases hcase with ⟨c1, c2, c3⟩ | ⟨-, -, -, c4⟩ | ⟨-, -, -, c4⟩ | ⟨c0, -⟩
  · refine ⟨c1, c2, fun x hx hxr h => ?_⟩
    rcases c3 f (by simp) x hx hxr h with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [Or.inl h', Or.inr h']
  · simp only [List.length_singleton] at c4; rcases hev with ⟨k, hk⟩; omega
  · rcases hev with ⟨k, hk⟩; rcases c4 with ⟨m, hm⟩; omega
  · exact absurd c0 (ends_ne hnd hl hr₁ hr₂)
theorem caseShort {H : SimpleGraph V} {N1 N2 AV : Set V} {L : List V} {r₁ r₂ f s : V}
    (hr₁ : L.head? = some r₁) (hr₂ : L.getLast? = some r₂) (hL : L = [s])
    (hcase : ((∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∃ x ∈ L, x ≠ r₁ ∧ H.Adj f x) ∧
              ∀ z ∈ [f], ∀ x ∈ AV, x ≠ r₁ → H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ L)) ∨
           ((∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∀ x ∈ N2, x ≠ r₂ → H.Adj f x) ∧
              (∀ z ∈ [f], ∀ x ∈ AV, H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ N2)) ∧
              [f].length % 2 = L.length % 2) ∨
           (f = f ∧ (∀ x, x ∈ N1 ∨ x ∈ N2 → x ≠ r₁ → x ≠ r₂ → H.Adj f x) ∧
              (∀ x ∈ AV, H.Adj f x → x ∈ N1 ∨ x ∈ N2 ∨ x ∈ L) ∧
              Even (L.length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N1, x ≠ r₁ → H.Adj f x) ∧
              (∀ x ∈ N2, x ≠ r₂ → H.Adj f x) ∧
              (∀ z ∈ [f], ∀ x ∈ AV, x ≠ r₁ → H.Adj z x →
                (z = f ∧ x ∈ N1) ∨ (z = f ∧ x ∈ N2)) ∧
              Even ([f].length - 1))) :
    (∀ x, x ∈ N1 ∨ x ∈ N2 → x ≠ s → H.Adj f x) ∧
      (∀ x ∈ AV, H.Adj f x → x ∈ N1 ∨ x ∈ N2 ∨ x = s) := by
  subst hL
  have e1 : r₁ = s := by simp at hr₁; exact hr₁.symm
  have e2 : r₂ = s := by simp at hr₂; exact hr₂.symm
  subst e1 e2
  rcases hcase with ⟨-, ⟨x, hx, hxr, -⟩, -⟩ | ⟨c1, c2, c3, -⟩ | ⟨-, c1, c2, -⟩ | ⟨-, c1, c2, c3, -⟩
  · simp at hx; exact absurd hx hxr
  · refine ⟨fun x hx hxs => ?_, fun x hx h => ?_⟩
    · rcases hx with hx | hx; exacts [c1 x hx hxs, c2 x hx hxs]
    · rcases c3 f (by simp) x hx h with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [Or.inl h', Or.inr (Or.inl h')]
  · refine ⟨fun x hx hxs => c1 x hx hxs hxs, fun x hx h => ?_⟩
    rcases c2 x hx h with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · simp at h'; exact Or.inr (Or.inr h')
  · refine ⟨fun x hx hxs => ?_, fun x hx h => ?_⟩
    · rcases hx with hx | hx; exacts [c1 x hx hxs, c2 x hx hxs]
    · by_cases hxs : x = r₂
      · exact Or.inr (Or.inr hxs)
      · rcases c3 f (by simp) x hx hxs h with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [Or.inl h', Or.inr (Or.inl h')]
theorem kvQ (Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ v : V) :
    v ∈ knotVerts Q₁ Q₂ [b₁, a₁] [b₂, a₂] ↔ (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) := by
  simp only [knotVerts, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, or_false]; tauto
theorem kvP (Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ v : V) :
    v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ↔ (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) := by
  simp only [knotVerts, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, or_false]; tauto
theorem memrev2 (a b v : V) : v ∈ [b, a] ↔ v ∈ [a, b] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto
theorem perm3a {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)) : (C ∧ A) ∨ (C ∧ B) ∨ (A ∧ B) := by
  tauto
theorem perm3b {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)) : (C ∧ B) ∨ (C ∧ A) ∨ (B ∧ A) := by
  tauto
theorem mP {Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ v : V}
    (h : v ∈ [a₁, b₁] ∨ v ∈ [a₂, b₂] ∨ v ∈ Q₁ ∨ v ∈ Q₂) :
    v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂ := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto
theorem mR {Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ v : V}
    (h : v ∈ [b₁, a₁] ∨ v ∈ [b₂, a₂] ∨ v ∈ Q₁.reverse ∨ v ∈ Q₂.reverse) :
    v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂ := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_reverse] at h; tauto
theorem mS1 {Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ v : V}
    (h : v ∈ [b₂, a₂] ∨ v ∈ [a₁, b₁] ∨ v ∈ Q₂ ∨ v ∈ Q₁.reverse) :
    v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂ := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_reverse] at h; tauto
theorem mS2 {Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ v : V}
    (h : v ∈ [a₂, b₂] ∨ v ∈ [b₁, a₁] ∨ v ∈ Q₂.reverse ∨ v ∈ Q₁) :
    v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂ := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_reverse] at h; tauto
end SPGT.S9H
open SPGT.S9H SPGT.S9D
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hP : P₁.length = 2 ∧ P₂.length = 2) (hQ : ¬ (Q₁.length = 2 ∧ Q₂.length = 2))
    (hnm : ∃ f ∈ F, ¬ (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4b G A B C D F) P₁ P₂ Q₁ Q₂ := by
  obtain ⟨f, hfF, hnmf⟩ := hnm
  by_cases hres : ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}
  · exact Or.inl ⟨f, hfF, hres⟩
  right
  have hfK : f ∉ knotVerts P₁ P₂ Q₁ Q₂ := fun h => Set.disjoint_left.mp hFdisj hfF h
  obtain ⟨a₁, b₁, rfl⟩ := len2 hP.1
  obtain ⟨a₂, b₂, rfl⟩ := len2 hP.2
  have h91 := knot_odd_lengths G hG _ _ _ _ hK
  have krev : IsKnot G [b₁, a₁] [b₂, a₂] Q₁.reverse Q₂.reverse := by
    have := knot_swap (knot_swap hK); simpa using this
  have ksw1 : IsKnot G [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse := knot_swap hK
  have ksw2 : IsKnot G [a₂, b₂] [b₁, a₁] Q₂.reverse Q₁ := by
    have := knot_swap krev; simpa using this
  have hKc : IsKnot Gᶜ Q₁ Q₂ [b₁, a₁] [b₂, a₂] := knot_compl hK
  have hK' := hK
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK'
  have hev1 : Even Q₁.length := by rcases h91.1.2.2.1 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hev2 : Even Q₂.length := by rcases h91.1.2.2.2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  obtain ⟨x₁, hx1⟩ := head_some i3.1
  obtain ⟨y₁, hy1⟩ := last_some i3.1
  obtain ⟨x₂, hx2⟩ := head_some i4.1
  obtain ⟨y₂, hy2⟩ := last_some i4.1
  have x1Q : x₁ ∈ Q₁ := List.mem_of_mem_head? hx1
  have y1Q : y₁ ∈ Q₁ := List.mem_of_getLast? hy1
  have x2Q : x₂ ∈ Q₂ := List.mem_of_mem_head? hx2
  have y2Q : y₂ ∈ Q₂ := List.mem_of_getLast? hy2
  have a1m : a₁ ∈ [a₁, b₁] := by simp
  have b1m : b₁ ∈ [a₁, b₁] := by simp
  have a2m : a₂ ∈ [a₂, b₂] := by simp
  have b2m : b₂ ∈ [a₂, b₂] := by simp
  have hab1 : a₁ ≠ b₁ := by have := i1.2.1; simpa using this
  have hab2 : a₂ ≠ b₂ := by have := i2.2.1; simpa using this
  have hGc : IsBerge Gᶜ := (SPGT.Tools.isBerge_compl G).mpr hG
  obtain ⟨hR, -, hV, hNall⟩ := SPGT.S9D.knot_appearance Gᶜ Q₁ Q₂ b₁ a₁ b₂ a₂ hKc hev1 hev2
  obtain ⟨hN0, hN1, hN2, hN3⟩ := hNall x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2
  have hJ := SPGT.S58.threeConn_K4_K33.1
  have hAV : ∀ v, v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) ↔
      (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) := by
    intro v; rw [hV]; exact kvQ Q₁ Q₂ a₁ b₁ a₂ b₂ v
  have hKm : ∀ v, v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ↔
      (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) := by
    intro v; exact kvP Q₁ Q₂ a₁ b₁ a₂ b₂ v
  have nc : ∀ v, (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) →
      (Gᶜ.Adj f v ↔ ¬ G.Adj f v) := by
    intro v hv
    rw [SimpleGraph.compl_adj]
    have : f ≠ v := fun e => hfK (by subst e; exact (hKm _).mpr hv)
    exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
  have hfA : f ∉ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]) :=
    fun h => hfK ((hKm f).mpr ((hAV f).mp h))
  have na1Q1 : a₁ ∉ Q₁ := (d1 a₁ a1m).2.1
  have na1Q2 : a₁ ∉ Q₂ := (d1 a₁ a1m).2.2
  have nb1Q1 : b₁ ∉ Q₁ := (d1 b₁ b1m).2.1
  have nb1Q2 : b₁ ∉ Q₂ := (d1 b₁ b1m).2.2
  have na2Q1 : a₂ ∉ Q₁ := (d2 a₂ a2m).1
  have na2Q2 : a₂ ∉ Q₂ := (d2 a₂ a2m).2
  have nb2Q1 : b₂ ∉ Q₁ := (d2 b₂ b2m).1
  have nb2Q2 : b₂ ∉ Q₂ := (d2 b₂ b2m).2
  have na1P2 : a₁ ∉ [a₂, b₂] := (d1 a₁ a1m).1
  have nb1P2 : b₁ ∉ [a₂, b₂] := (d1 b₁ b1m).1
  have ne : ∀ u v : V, u ∈ Q₁ ∨ u ∈ Q₂ → v ∉ Q₁ → v ∉ Q₂ → u ≠ v := by
    intro u v hu h1 h2 e; subst e; rcases hu with h | h; exacts [h1 h, h2 h]
  have na1a2 : a₁ ≠ a₂ := fun e => na1P2 (e ▸ a2m)
  have na1b2 : a₁ ≠ b₂ := fun e => na1P2 (e ▸ b2m)
  have nb1a2 : b₁ ≠ a₂ := fun e => nb1P2 (e ▸ a2m)
  have nb1b2 : b₁ ≠ b₂ := fun e => nb1P2 (e ▸ b2m)
  have hnl : ¬ SPGT.IsLocal (⊤ : SimpleGraph (Fin 4)) (SPGT.appS (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      (SPGT.attachments Gᶜ {f} (SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))) := by
    intro hloc
    apply hres
    have hTK : SPGT.attachments Gᶜ {f} (SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
        ⊆ knotVerts Q₁ Q₂ [b₁, a₁] [b₂, a₂] := by
      intro v hv; have := hv.1; rwa [hV] at this
    have hL := locTransfer hKc hx1 hy1 hx2 hy2 hN0 hN1 hN2 hN3 _ hTK hloc
    refine locCongr hL (memrev2 a₁ b₁) (memrev2 a₂ b₂) ?_ ?_
    · intro v hv
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hv
      have hm := (hKm v).mp hv.1
      refine ⟨(hAV v).mpr hm, f, rfl, (nc v hm).mpr (fun h => hv.2 ⟨hv.1, h⟩)⟩
    · intro v hv
      exact (kvQ Q₁ Q₂ b₁ a₁ b₂ a₂ v).mpr (by
        have := (hKm v).mp hv.1
        rcases this with h | h | h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h;
          exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))])
  have hnm' : ¬ SPGT.IsMajor (⊤ : SimpleGraph (Fin 4)) Gᶜ (SPGT.appS (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂])) f := by
    rintro ⟨-, hsat⟩
    rw [sat_iff hR] at hsat
    apply hnmf
    intro a₁' b₁' a₂' b₂' x₁' y₁' x₂' y₂' e1' e2' e3' e4' e5' e6' e7' e8'
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at e1' e2' e3' e4'
    rw [hx1, Option.some.injEq] at e5'
    rw [hy1, Option.some.injEq] at e6'
    rw [hx2, Option.some.injEq] at e7'
    rw [hy2, Option.some.injEq] at e8'
    subst e1' e2' e3' e4' e5' e6' e7' e8'
    have cv : ∀ v, (v = a₁ ∨ v = b₁ ∨ v = a₂ ∨ v = b₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) →
        v ∈ {x | Gᶜ.Adj f x} → v ∈ {v | v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ ∧ ¬ G.Adj f v} :=
      fun v hm h => ⟨(hKm v).mpr hm, (nc v hm).mp h⟩
    have s0 := hsat 0; have s1 := hsat 1; have s2 := hsat 2; have s3 := hsat 3
    rw [hN0] at s0; rw [hN1] at s1; rw [hN2] at s2; rw [hN3] at s3
    have D0 := mono3 (cv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x1Q)))))) (cv _ (Or.inr (Or.inl rfl)))
      (cv _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (sub3_conv (ne _ _ (Or.inl x1Q) nb1Q1 nb1Q2) (ne _ _ (Or.inl x1Q) nb2Q1 nb2Q2) nb1b2 s0)
    have D1 := mono3 (cv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl y1Q)))))) (cv _ (Or.inl rfl))
      (cv _ (Or.inr (Or.inr (Or.inl rfl))))
      (sub3_conv (ne _ _ (Or.inl y1Q) na1Q1 na1Q2) (ne _ _ (Or.inl y1Q) na2Q1 na2Q2) na1a2 s1)
    have D2 := mono3 (cv _ (Or.inr (Or.inl rfl))) (cv _ (Or.inr (Or.inr (Or.inl rfl))))
      (cv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x2Q))))))
      (sub3_conv nb1a2 (ne _ _ (Or.inr x2Q) nb1Q1 nb1Q2).symm (ne _ _ (Or.inr x2Q) na2Q1 na2Q2).symm s2)
    have D3 := mono3 (cv _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (cv _ (Or.inl rfl))
      (cv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr y2Q))))))
      (sub3_conv na1b2.symm (ne _ _ (Or.inr y2Q) nb2Q1 nb2Q2).symm (ne _ _ (Or.inr y2Q) na1Q1 na1Q2).symm s3)
    exact ⟨D0, D1, perm3a D2, perm3b D3⟩
  obtain ⟨p₁, p₂, h₁, h₂, h58⟩ :=
    SPGT.S58.crst_5_8_single Gᶜ hGc (⊤ : SimpleGraph (Fin 4)) hJ _ hR f hfA hnl hnm'
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
  subst h₁ h₂
  rcases h58 with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨u, w, r₁, r₂, hb, hr₁, hr₂, hcase⟩
  · exact absurd (SPGT.S9D.outcome1_enlargement_K4 Gᶜ hGc _ hR [f] (ip_single _ f)
      (by simpa using hfA) f f rfl rfl c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth) hEnl.2
  rcases fin4 u with rfl | rfl | rfl | rfl <;> rcases fin4 w with rfl | rfl | rfl | rfl
  · 
    exact absurd hb (by simp)
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 0 1 = Q₁ := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c2, c3⟩ := caseLong hr₁ hr₂ i3.2.1 l3 hev1 hcase
    have er : r₁ = x₁ := by rw [hx1] at hr₁; exact (Option.some.inj hr₁).symm
    rw [er] at c1 c2 c3
    rw [hN0] at c1 c3
    refine Or.inr (Or.inr (Or.inl ?_))
    refine L4b hK hx1 hfF ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) ((ne _ _ (Or.inl x1Q) nb1Q1 nb1Q2)).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) ((ne _ _ (Or.inl x1Q) nb2Q1 nb2Q2)).symm)
    · intro v hv hvx hn
      have hm := mP hv
      rcases c3 v ((hAV v).mpr hm) hvx ((nc v hm).mpr hn) with h | h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact absurd h hvx
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · obtain ⟨v, hv, hvx, h⟩ := c2
      exact ⟨v, hv, hvx, (nc v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))).mp h⟩
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 0 2 = [b₁] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN0, hN2] at c1 c3
    refine Or.inl (Or.inr (Or.inl ?_))
    refine L2 krev (by rw [List.getLast?_reverse]; exact hx1) (by rw [List.getLast?_reverse]; exact hx2) hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x1Q)))))).mp (c1 x₁ (by simp) (ne _ _ (Or.inl x1Q) nb1Q1 nb1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) (nb1b2).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x2Q)))))).mp (c1 x₂ (by simp) (ne _ _ (Or.inr x2Q) nb1Q1 nb1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) (nb1a2).symm)
    · intro v hv hn
      have hm := mR hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 0 3 = [b₂] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN0, hN3] at c1 c3
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    refine L2 ksw1 hy2 (by rw [List.getLast?_reverse]; exact hx1) hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr y2Q)))))).mp (c1 y₂ (by simp) (ne _ _ (Or.inr y2Q) nb2Q1 nb2Q2))
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) na1b2)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x1Q)))))).mp (c1 x₁ (by simp) (ne _ _ (Or.inl x1Q) nb2Q1 nb2Q2))
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) nb1b2)
    · intro v hv hn
      have hm := mS1 hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 1 0 = Q₁.reverse := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c2, c3⟩ := caseLong hr₁ hr₂ (List.nodup_reverse.mpr i3.2.1) (by simpa using l3) (by simpa using hev1) hcase
    have er : r₁ = y₁ := by rw [List.head?_reverse, hy1] at hr₁; exact (Option.some.inj hr₁).symm
    rw [er] at c1 c2 c3
    rw [hN1] at c1 c3
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine L4b krev (by rw [List.head?_reverse]; exact hy1) hfF ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) ((ne _ _ (Or.inl y1Q) na1Q1 na1Q2)).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) ((ne _ _ (Or.inl y1Q) na2Q1 na2Q2)).symm)
    · intro v hv hvx hn
      have hm := mR hv
      rcases c3 v ((hAV v).mpr hm) hvx ((nc v hm).mpr hn) with h | h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact absurd h hvx
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · obtain ⟨v, hv, hvx, h⟩ := c2
      exact ⟨v, hv, hvx, (nc v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_reverse.mp hv))))))).mp h⟩
  · 
    exact absurd hb (by simp)
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 1 2 = [a₂] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN1, hN2] at c1 c3
    refine Or.inl (Or.inr (Or.inr (Or.inr ?_)))
    refine L2 ksw2 (by rw [List.getLast?_reverse]; exact hx2) hy1 hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x2Q)))))).mp (c1 x₂ (by simp) (ne _ _ (Or.inr x2Q) na2Q1 na2Q2))
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) nb1a2)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl y1Q)))))).mp (c1 y₁ (by simp) (ne _ _ (Or.inl y1Q) na2Q1 na2Q2))
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) na1a2)
    · intro v hv hn
      have hm := mS2 hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 1 3 = [a₁] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN1, hN3] at c1 c3
    refine Or.inl (Or.inl ?_)
    refine L2 hK hy1 hy2 hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl y1Q)))))).mp (c1 y₁ (by simp) (ne _ _ (Or.inl y1Q) na1Q1 na1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) (na1a2).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr y2Q)))))).mp (c1 y₂ (by simp) (ne _ _ (Or.inr y2Q) na1Q1 na1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) (na1b2).symm)
    · intro v hv hn
      have hm := mP hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 2 0 = [b₁] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN2, hN0] at c1 c3
    refine Or.inl (Or.inr (Or.inl ?_))
    refine L2 krev (by rw [List.getLast?_reverse]; exact hx1) (by rw [List.getLast?_reverse]; exact hx2) hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x1Q)))))).mp (c1 x₁ (by simp) (ne _ _ (Or.inl x1Q) nb1Q1 nb1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) (nb1b2).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x2Q)))))).mp (c1 x₂ (by simp) (ne _ _ (Or.inr x2Q) nb1Q1 nb1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) (nb1a2).symm)
    · intro v hv hn
      have hm := mR hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 2 1 = [a₂] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN2, hN1] at c1 c3
    refine Or.inl (Or.inr (Or.inr (Or.inr ?_)))
    refine L2 ksw2 (by rw [List.getLast?_reverse]; exact hx2) hy1 hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x2Q)))))).mp (c1 x₂ (by simp) (ne _ _ (Or.inr x2Q) na2Q1 na2Q2))
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) nb1a2)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl y1Q)))))).mp (c1 y₁ (by simp) (ne _ _ (Or.inl y1Q) na2Q1 na2Q2))
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) na1a2)
    · intro v hv hn
      have hm := mS2 hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    exact absurd hb (by simp)
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 2 3 = Q₂ := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c2, c3⟩ := caseLong hr₁ hr₂ i4.2.1 l4 hev2 hcase
    have er : r₁ = x₂ := by rw [hx2] at hr₁; exact (Option.some.inj hr₁).symm
    rw [er] at c1 c2 c3
    rw [hN2] at c1 c3
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    refine L4b ksw1 hx2 hfF ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) ((ne _ _ (Or.inr x2Q) na2Q1 na2Q2)).symm)
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) ((ne _ _ (Or.inr x2Q) nb1Q1 nb1Q2)).symm)
    · intro v hv hvx hn
      have hm := mS1 hv
      rcases c3 v ((hAV v).mpr hm) hvx ((nc v hm).mpr hn) with h | h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact absurd h hvx
      · exact Or.inr (Or.inr h)
    · obtain ⟨v, hv, hvx, h⟩ := c2
      exact ⟨v, hv, hvx, (nc v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))).mp h⟩
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 3 0 = [b₂] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN3, hN0] at c1 c3
    refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
    refine L2 ksw1 hy2 (by rw [List.getLast?_reverse]; exact hx1) hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr y2Q)))))).mp (c1 y₂ (by simp) (ne _ _ (Or.inr y2Q) nb2Q1 nb2Q2))
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) na1b2)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x1Q)))))).mp (c1 x₁ (by simp) (ne _ _ (Or.inl x1Q) nb2Q1 nb2Q2))
    · exact (nc _ (Or.inr (Or.inl rfl))).mp (c1 b₁ (by simp) nb1b2)
    · intro v hv hn
      have hm := mS1 hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 3 1 = [a₁] := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c3⟩ := caseShort hr₁ hr₂ rfl hcase
    rw [hN3, hN1] at c1 c3
    refine Or.inl (Or.inl ?_)
    refine L2 hK hy1 hy2 hfF ?_ ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl y1Q)))))).mp (c1 y₁ (by simp) (ne _ _ (Or.inl y1Q) na1Q1 na1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inl rfl)))).mp (c1 a₂ (by simp) (na1a2).symm)
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr y2Q)))))).mp (c1 y₂ (by simp) (ne _ _ (Or.inr y2Q) na1Q1 na1Q2))
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) (na1b2).symm)
    · intro v hv hn
      have hm := mP hv
      have h := c3 v ((hAV v).mpr hm) ((nc v hm).mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with (h | h | h) | (h | h | h) | h <;> simp [h]
  · 
    have hL : knotR Q₁ Q₂ [b₁, a₁] [b₂, a₂] 3 2 = Q₂.reverse := by simp [knotR]
    rw [hL] at hr₁ hr₂ hcase
    obtain ⟨c1, c2, c3⟩ := caseLong hr₁ hr₂ (List.nodup_reverse.mpr i4.2.1) (by simpa using l4) (by simpa using hev2) hcase
    have er : r₁ = y₂ := by rw [List.head?_reverse, hy2] at hr₁; exact (Option.some.inj hr₁).symm
    rw [er] at c1 c2 c3
    rw [hN3] at c1 c3
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    refine L4b ksw2 (by rw [List.head?_reverse]; exact hy2) hfF ?_ ?_ ?_ ?_
    · exact (nc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp (c1 b₂ (by simp) ((ne _ _ (Or.inr y2Q) nb2Q1 nb2Q2)).symm)
    · exact (nc _ (Or.inl rfl)).mp (c1 a₁ (by simp) ((ne _ _ (Or.inr y2Q) na1Q1 na1Q2)).symm)
    · intro v hv hvx hn
      have hm := mS2 hv
      rcases c3 v ((hAV v).mpr hm) hvx ((nc v hm).mpr hn) with h | h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h hvx
      · exact Or.inr (Or.inr h)
    · obtain ⟨v, hv, hvx, h⟩ := c2
      exact ⟨v, hv, hvx, (nc v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_reverse.mp hv))))))).mp h⟩
  · 
    exact absurd hb (by simp)
