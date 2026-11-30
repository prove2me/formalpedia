-- Prove2me | Definitions.hex_0c.hex_69.Def_SPGT_S13ELib
-- name    : SPGT_S13ELib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:11.591483+00:00
-- url     : https://prove2.me/theorems/0c696669-e60b-56ac-aad3-23fd166ea8be
-- title:
--   Section 13 toolkit: strips, staircases, right-sequences, trajectories
-- statement:
--   A library of elementary, fully proved facts about step-connected strips, staircases, right-sequences and trajectories, used in Section 13 of Chudnovsky–Robertson–Seymour–Thomas (the long odd prism).
--
--   It contains:
--
--   1. **Reachability inside a vertex set.** For a set $S$ of vertices, $SG(G,S)$ is the graph keeping only the edges of $G$ with both ends in $S$. The library relates reachability in $SG(G,S)$ to connectedness of $S$, and shows that the set of vertices reachable from $s$ inside $S$ is a component of $S$.
--   2. **Step-connected strips $(A,C,B)$.** Every vertex of $A\cup B\cup C$ has a nonneighbour in $B$, every $b\in B$ is the end of a rung and has a neighbour in $A\cup C$, and $A\cup C$ is connected.
--   3. **Banisters and staircases.** In a banister $a_0$-$R_0$-$b_0$, the only $A$-complete vertex is $a_0$ and the only $B$-complete vertex is $b_0$; in a staircase, $a_0$ and $b_0$ are nonadjacent. Exchanging the roles of $A$ and $B$ (and reversing the banister) preserves step-connectedness, (maximal) staircases, stars and major vertices.
--   4. **Right-sequences and trajectories** (CRST p. 145). A one-vertex sequence formed by a $B$-complete vertex that is neither $A$-complete nor $A$-anticomplete is a right-sequence; the axioms needed to extend a right-sequence by one vertex; existence of a right-sequence of maximum length; existence of trajectories; and the fact that the trajectory $v$-$w_1$-$\cdots$-$w_n$ of a vertex is an antipath.
--   5. **Path tools.** Prefixes, reversals and one-vertex extensions of induced paths, explicit paths on three and four vertices, induced paths through a connected set, and the transfer of a balanced skew partition from $\overline{G}$ to $G$.
--
--   **Formalization Note** Paths are lists; antipaths are induced paths of the complement graph $G^{c}$. The library builds on the published Roussel–Rubio library `SPGT_RRLib` (index-function paths `IP`).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), Section 13, pp. 144-152, https://annals.math.princeton.edu/2006/164-1/p02

import Mathlib
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_75.hex_84.Def_SPGT_OddPrism
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin

set_option autoImplicit false

namespace SPGT.S13E

open StrongPerfectGraph.OddPrism

variable {V : Type*}

theorem mainIP_iff {H : SimpleGraph V} {p : List V} :
    StrongPerfectGraph.Main.IsInducedPath H p ↔ IsInducedPath H p := Iff.rfl

theorem isInducedPath_reverse {H : SimpleGraph V} {p : List V} (h : IsInducedPath H p) :
    IsInducedPath H p.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega

theorem isInducedPath_adj_iff {H : SimpleGraph V} {p : List V} (h : IsInducedPath H p)
    {i j : ℕ} {x y : V} (hx : p[i]? = some x) (hy : p[j]? = some y) :
    H.Adj x y ↔ (i + 1 = j ∨ j + 1 = i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact h.2.2 ⟨i, hi⟩ ⟨j, hj⟩

theorem nodup_idx {l : List V} (h : l.Nodup) {i j : ℕ} {x : V} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hh⟩ := List.getElem?_eq_some_iff.mp hj
  exact (h.getElem_inj_iff.mp hh.symm)

/-- `H` restricted to edges inside `S`. -/
noncomputable def SG [Fintype V] (G : SimpleGraph V) (S : Set V) : SimpleGraph V :=
  by classical exact SPGT.RR.Hgraph G (Finset.univ.filter (· ∈ S))

theorem SG_adj [Fintype V] {G : SimpleGraph V} {S : Set V} {u w : V} :
    (SG G S).Adj u w ↔ G.Adj u w ∧ u ∈ S ∧ w ∈ S := by
  classical
  unfold SG
  simp [SPGT.RR.Hgraph]

theorem SG_mono [Fintype V] (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) : SG G S ≤ SG G T := by
  intro u w huw
  rw [SG_adj] at huw ⊢
  exact ⟨huw.1, h huw.2.1, h huw.2.2⟩

theorem reach_closed [Fintype V] {G : SimpleGraph V} {S : Set V} (P : V → Prop) {s t : V}
    (hs : P s) (hstep : ∀ u w, P u → G.Adj u w → u ∈ S → w ∈ S → P w)
    (hr : (SG G S).Reachable s t) : P t := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hs
  | tail _ hbc ih =>
    rw [SG_adj] at hbc
    exact hstep _ _ ih hbc.1 hbc.2.1 hbc.2.2

theorem reach_mem [Fintype V] {G : SimpleGraph V} {S : Set V} {s t : V} (hs : s ∈ S)
    (hr : (SG G S).Reachable s t) : t ∈ S :=
  reach_closed (· ∈ S) hs (fun _ _ _ _ _ hw => hw) hr

theorem reach_of_connected [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hS : StrongPerfectGraph.Main.IsConnectedSet G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (SG G S).Reachable u v := by
  have h := hS u hu v hv
  let f : G.induce S →g SG G S :=
    ⟨fun x => x.1, fun {x y} hxy => by
      rw [SG_adj]; exact ⟨by simpa using hxy, x.2, y.2⟩⟩
  exact h.map f

theorem connected_of_reach [Fintype V] (G : SimpleGraph V) (S : Set V) (s : V) :
    StrongPerfectGraph.Main.IsConnectedSet G {v | (SG G S).Reachable s v} := by
  set F := {v | (SG G S).Reachable s v} with hF
  have hsF : s ∈ F := SimpleGraph.Reachable.refl s
  have key : ∀ u, Relation.ReflTransGen (SG G S).Adj s u → ∀ hu : u ∈ F,
      (G.induce F).Reachable ⟨s, hsF⟩ ⟨u, hu⟩ := by
    intro u h
    induction h with
    | refl => intro _; rfl
    | @tail b c hb hbc ih =>
      intro hc
      have hbF : b ∈ F := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hb
      refine (ih hbF).trans (SimpleGraph.Adj.reachable ?_)
      rw [SG_adj] at hbc
      simpa using hbc.1
  intro u hu v hv
  have h1 := key u ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hu) hu
  have h2 := key v ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hv) hv
  exact h1.symm.trans h2

theorem isComponentOf_reach [Fintype V] (G : SimpleGraph V) {S : Set V} {s : V} (hs : s ∈ S) :
    StrongPerfectGraph.Main.IsComponentOf G S {v | (SG G S).Reachable s v} := by
  refine ⟨⟨s, SimpleGraph.Reachable.refl s⟩, fun v hv => reach_mem hs hv,
    connected_of_reach G S s, ?_⟩
  intro D hCD hDS hD d hd
  have hsD : s ∈ D := hCD (SimpleGraph.Reachable.refl s)
  exact (reach_of_connected hD hsD hd).mono (SG_mono G hDS)

theorem isConnectedSet_singleton (G : SimpleGraph V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G {v} := by
  intro u hu w hw
  have h1 : u = v := hu
  have h2 : w = v := hw
  subst h1; subst h2
  rfl

theorem isConnectedSet_of_reach [Fintype V] {G : SimpleGraph V} {S : Set V} {s : V}
    (h : ∀ v ∈ S, (SG G S).Reachable s v) (hs : s ∈ S) :
    StrongPerfectGraph.Main.IsConnectedSet G S := by
  have hEq : {v | (SG G S).Reachable s v} = S := by
    ext v
    exact ⟨fun hv => reach_mem hs hv, fun hv => h v hv⟩
  have := connected_of_reach G S s
  rwa [hEq] at this

/-! ## Step-connected strips -/

theorem dsRung_rung {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) : IsRung G A C B p := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  have haA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).mpr rfl
  have hbB : b ∈ B := (hB b (List.mem_of_getLast? hb)).mpr rfl
  exact ⟨hp, a, b, ha, hb, haA, hbB, hC⟩

theorem exists_nonnbr_B {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {v : V} (hv : v ∈ A ∪ B ∪ C) : ∃ b ∈ B, ¬ G.Adj v b := by
  obtain ⟨hstrip, hstep, -, -⟩ := hS
  obtain ⟨hAB, -, -, -, -, -⟩ := hstrip
  obtain ⟨r1, r2, ⟨hR1, hR2, -, hadj⟩, hvr⟩ := hstep v hv
  obtain ⟨-, a1, b1, ha1, hb1, ha1A, hb1B, -⟩ := hR1
  obtain ⟨-, a2, b2, ha2, hb2, ha2A, hb2B, -⟩ := hR2
  have hb2r : b2 ∈ r2 := List.mem_of_getLast? hb2
  have hb1r : b1 ∈ r1 := List.mem_of_getLast? hb1
  rcases hvr with hv1 | hv2
  · by_cases h : G.Adj v b2
    · rcases (hadj v hv1 b2 hb2r).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [ha2] at h2
        cases h2
        exact absurd hb2B (Set.disjoint_left.mp hAB ha2A)
      · rw [hb1] at h1
        cases h1
        exact ⟨_, hb1B, G.loopless.irrefl _⟩
    · exact ⟨b2, hb2B, h⟩
  · by_cases h : G.Adj v b1
    · rcases (hadj b1 hb1r v hv2).mp h.symm with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [ha1] at h1
        cases h1
        exact absurd hb1B (Set.disjoint_left.mp hAB ha1A)
      · rw [hb2] at h2
        cases h2
        exact ⟨_, hb2B, G.loopless.irrefl _⟩
    · exact ⟨b1, hb1B, h⟩

theorem rung_to {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {b : V} (hb : b ∈ B) : ∃ R, IsRung G A C B R ∧ R.getLast? = some b := by
  obtain ⟨⟨-, -, -, -, -, hr⟩, -⟩ := hS
  obtain ⟨p, hp, hbp⟩ := hr b (by simp [hb])
  obtain ⟨hpi, a, b', ha, hb', hA, hB, hC⟩ := hp
  have : b = b' := (hB b hbp).mp hb
  subst this
  exact ⟨p, dsRung_rung ⟨hpi, a, b, ha, hb', hA, hB, hC⟩, hb'⟩

theorem rung_len {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {R : List V} (hR : IsRung G A C B R) : 2 ≤ R.length := by
  obtain ⟨⟨hAB, -⟩, -⟩ := hS
  obtain ⟨⟨hne, hnd, -⟩, a, b, ha, hb, haA, hbB, -⟩ := hR
  by_contra hlt
  have h1 : R.length = 1 := by
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
  simp at ha hb
  subst ha; subst hb
  exact Set.disjoint_left.mp hAB haA hbB

theorem B_has_nbr {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {b : V} (hb : b ∈ B) : ∃ s ∈ A ∪ C, G.Adj b s := by
  obtain ⟨R, hR, hRb⟩ := rung_to hS hb
  have h2 := rung_len hS hR
  obtain ⟨hRi, a, b', ha, hb', haA, hb'B, hC⟩ := hR
  rw [hRb] at hb'
  cases hb'
  have hlast : R[R.length - 1]? = some b := by rw [← List.getLast?_eq_getElem?]; exact hRb
  have hx : R[R.length - 2]? = some (R[R.length - 2]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  refine ⟨R[R.length - 2]'(by omega), ?_, ?_⟩
  · have hne : R[R.length - 2]'(by omega) ≠ b := by
      intro h
      have := nodup_idx hRi.2.1 hx (h ▸ hlast)
      omega
    by_cases hxa : R[R.length - 2]'(by omega) = a
    · left; rw [hxa]; exact haA
    · right; exact hC _ (List.getElem_mem _) hxa hne
  · rw [isInducedPath_adj_iff hRi hlast hx]
    omega

theorem path_reach [Fintype V] {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p)
    {S : Set V} : ∀ i (hi : i < p.length), (∀ j (hj : j ≤ i), p[j]'(by omega) ∈ S) →
      (SG G S).Reachable (p[0]'(by omega)) (p[i]) := by
  intro i
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro hi hS
    refine (ih (by omega) (fun j hj => hS j (by omega))).trans (SimpleGraph.Adj.reachable ?_)
    rw [SG_adj]
    refine ⟨?_, hS i (by omega), hS (i + 1) le_rfl⟩
    have := hp.2.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩
    simp only [List.get_eq_getElem] at this
    exact this.mpr (by simp)

theorem A_reach [Fintype V] {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {a₁ : V} (ha₁ : a₁ ∈ A) : ∀ a ∈ A, (SG G A).Reachable a₁ a := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a', ha'A, ha'r⟩ := hcon
  obtain ⟨-, -, hpart, -⟩ := hS
  obtain ⟨r1, r2, ⟨hR1, hR2, -, hadj⟩, ⟨x, hxX, hx⟩, ⟨y, hyY, hy⟩⟩ :=
    hpart {a ∈ A | (SG G A).Reachable a₁ a} {a ∈ A | ¬ (SG G A).Reachable a₁ a}
      ⟨a₁, ha₁, SimpleGraph.Reachable.refl _⟩ ⟨a', ha'A, ha'r⟩
      (Set.disjoint_left.mpr fun v h1 h2 => h2.2 h1.2)
      (by ext v; by_cases h : (SG G A).Reachable a₁ v <;> simp [h])
  have hxy : G.Adj x y := (hadj x (List.mem_of_mem_head? hx) y (List.mem_of_mem_head? hy)).mpr
    (Or.inl ⟨hx, hy⟩)
  exact hyY.2 (hxX.2.trans (SimpleGraph.Adj.reachable (SG_adj.mpr ⟨hxy, hxX.1, hyY.1⟩)))

theorem AC_connected [Fintype V] {G : SimpleGraph V} {A C B : Set V}
    (hS : IsStepConnected G A C B) : StrongPerfectGraph.Main.IsConnectedSet G (A ∪ C) := by
  have hS0 := hS
  obtain ⟨a₁, ha₁⟩ := hS.1.2.2.2.1
  refine isConnectedSet_of_reach (s := a₁) ?_ (Or.inl ha₁)
  intro v hv
  rcases hv with hvA | hvC
  · exact (A_reach hS ha₁ v hvA).mono (SG_mono G Set.subset_union_left)
  · obtain ⟨⟨hAB, hAC, hBC, -, -, hr⟩, -⟩ := hS
    obtain ⟨p, hp, hvp⟩ := hr v (by simp [hvC])
    obtain ⟨hpi, a, b, ha, hb, hA, hB, hC⟩ := hp
    have hpi' : IsInducedPath G p := hpi
    have hpos : 0 < p.length := List.length_pos_iff.mpr hpi.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvp
    have hlast : p[p.length - 1]? = some b := by rw [← List.getLast?_eq_getElem?]; exact hb
    have hi' : i < p.length - 1 := by
      by_contra hh
      have : i = p.length - 1 := by omega
      have hpb : p[i] = b := by
        have h4 : p[i]? = some b := by rw [show i = p.length - 1 by omega]; exact hlast
        exact (List.getElem?_eq_some_iff.mp h4).2
      have hbB : p[i] ∈ B := (hB _ (List.getElem_mem _)).mpr hpb
      exact Set.disjoint_left.mp hBC hbB hvC
    have h0 : p[0] = a := by
      have h := ha; rw [List.head?_eq_getElem?] at h
      exact (List.getElem?_eq_some_iff.mp h).2
    have hreach := path_reach hpi' (S := A ∪ C) i hi (fun j hj => by
      by_cases hja : p[j]'(by omega) = a
      · left; rw [hja]; exact (hA a (List.mem_of_mem_head? ha)).mpr rfl
      · right
        refine hC _ (List.getElem_mem _) hja ?_
        intro hjb
        have hj' : p[j]? = some b := by rw [List.getElem?_eq_getElem (by omega), hjb]
        have := nodup_idx hpi.2.1 hj' hlast
        omega)
    rw [h0] at hreach
    have haA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).mpr rfl
    exact ((A_reach hS0 ha₁ a haA).mono (SG_mono G Set.subset_union_left)).trans hreach

/-! ## Banisters -/

theorem banister_ends {G : SimpleGraph V} {A C B : Set V} {r : List V} (h : IsBanister G A C B r)
    {a₀ b₀ : V} (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀) :
    IsLeftStar G A C B a₀ ∧ IsRightStar G A C B b₀ ∧
      ∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
  obtain ⟨-, -, a, b, ha, hb, hL, hR, hI⟩ := h
  rw [ha₀] at ha; cases ha
  rw [hb₀] at hb; cases hb
  exact ⟨hL, hR, hI⟩

theorem banister_mem_Acomplete {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsBanister G A C B r) {a₀ : V} (ha₀ : r.head? = some a₀) (hA : A.Nonempty)
    {x : V} (hx : x ∈ r) (hxA : ∀ a ∈ A, G.Adj x a) : x = a₀ := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, r.getLast? = some b₀ := by
    cases hr : r.getLast? with
    | none => simp_all
    | some b => exact ⟨b, rfl⟩
  obtain ⟨-, hR, hI⟩ := banister_ends h ha₀ hb₀
  obtain ⟨a, ha⟩ := hA
  by_contra hne
  by_cases hxb : x = b₀
  · subst hxb
    exact hR.2.2 a (Or.inl ha) (hxA a ha) |>.elim
  · exact hI x hx hne hxb a (by simp [ha]) (hxA a ha)

theorem banister_mem_Bcomplete {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsBanister G A C B r) {b₀ : V} (hb₀ : r.getLast? = some b₀) (hB : B.Nonempty)
    {x : V} (hx : x ∈ r) (hxB : ∀ b ∈ B, G.Adj x b) : x = b₀ := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, r.head? = some a₀ := by
    cases hr : r.head? with
    | none => simp_all
    | some b => exact ⟨b, rfl⟩
  obtain ⟨hL, -, hI⟩ := banister_ends h ha₀ hb₀
  obtain ⟨b, hb⟩ := hB
  by_contra hne
  by_cases hxa : x = a₀
  · subst hxa
    exact hL.2.2 b (Or.inl hb) (hxB b hb)
  · exact hI x hx hxa hne b (by simp [hb]) (hxB b hb)

theorem staircase_ends_nonadj {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsStaircase G A C B r) {a₀ b₀ : V} (ha₀ : r.head? = some a₀)
    (hb₀ : r.getLast? = some b₀) : ¬ G.Adj a₀ b₀ := by
  obtain ⟨-, ⟨hri, -⟩, hlen⟩ := h
  have h0 : r[0]? = some a₀ := by rw [← List.head?_eq_getElem?]; exact ha₀
  have h1 : r[r.length - 1]? = some b₀ := by rw [← List.getLast?_eq_getElem?]; exact hb₀
  rw [isInducedPath_adj_iff hri h0 h1]
  omega

/-! ## Swapping the two sides of a strip -/

theorem dsRung_swap {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) :
    StrongPerfectGraph.DoubleSplit.IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨isInducedPath_reverse hp, b, a, by rw [List.head?_reverse]; exact hb,
    by rw [List.getLast?_reverse]; exact ha, fun v hv => hB v (List.mem_reverse.mp hv),
    fun v hv => hA v (List.mem_reverse.mp hv), fun v hv h1 h2 => hC v (List.mem_reverse.mp hv) h2 h1⟩

theorem rung_swap {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  exact ⟨isInducedPath_reverse hp, b, a, by rw [List.head?_reverse]; exact hb,
    by rw [List.getLast?_reverse]; exact ha, hB, hA,
    fun v hv h1 h2 => hC v (List.mem_reverse.mp hv) h2 h1⟩

theorem step_swap {G : SimpleGraph V} {A C B : Set V} {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) : IsStep G B C A r₁.reverse r₂.reverse := by
  obtain ⟨h1, h2, hd, hadj⟩ := h
  refine ⟨rung_swap h1, rung_swap h2, fun x hx hx2 => hd x (List.mem_reverse.mp hx)
    (List.mem_reverse.mp hx2), fun x hx y hy => ?_⟩
  rw [hadj x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
  simp only [List.head?_reverse, List.getLast?_reverse]
  exact Or.comm

theorem union_swap (A B C : Set V) : B ∪ A ∪ C = A ∪ B ∪ C := by
  rw [Set.union_comm B A]

theorem stepConnected_swap {G : SimpleGraph V} {A C B : Set V}
    (h : IsStepConnected G A C B) : IsStepConnected G B C A := by
  obtain ⟨⟨hAB, hAC, hBC, hA, hB, hr⟩, hst, hpA, hpB⟩ := h
  refine ⟨⟨hAB.symm, hBC, hAC, hB, hA, fun v hv => ?_⟩, fun v hv => ?_, fun X Y hX hY hXY hU => ?_,
    fun X Y hX hY hXY hU => ?_⟩
  · rw [union_swap] at hv
    obtain ⟨p, hp, hvp⟩ := hr v hv
    exact ⟨p.reverse, dsRung_swap hp, List.mem_reverse.mpr hvp⟩
  · rw [union_swap] at hv
    obtain ⟨r₁, r₂, hs, hvr⟩ := hst v hv
    exact ⟨r₁.reverse, r₂.reverse, step_swap hs, by simpa using hvr⟩
  · obtain ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hpB X Y hX hY hXY hU
    exact ⟨r₁.reverse, r₂.reverse, step_swap hs, ⟨x, hx, by rw [List.head?_reverse]; exact hx1⟩,
      ⟨y, hy, by rw [List.head?_reverse]; exact hy1⟩⟩
  · obtain ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hpA X Y hX hY hXY hU
    exact ⟨r₁.reverse, r₂.reverse, step_swap hs, ⟨x, hx, by rw [List.getLast?_reverse]; exact hx1⟩,
      ⟨y, hy, by rw [List.getLast?_reverse]; exact hy1⟩⟩

theorem leftStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsLeftStar G B C A v ↔ IsRightStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [union_swap]

theorem rightStar_swap {G : SimpleGraph V} {A C B : Set V} {v : V} :
    IsRightStar G B C A v ↔ IsLeftStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [union_swap]

theorem banister_swap {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsBanister G A C B r) : IsBanister G B C A r.reverse := by
  obtain ⟨hp, hout, a, b, ha, hb, hL, hR, hI⟩ := h
  refine ⟨isInducedPath_reverse hp, fun x hx => by rw [union_swap]; exact hout x (List.mem_reverse.mp hx),
    b, a, by rw [List.head?_reverse]; exact hb, by rw [List.getLast?_reverse]; exact ha,
    leftStar_swap.mpr hR, rightStar_swap.mpr hL, fun x hx h1 h2 => ?_⟩
  rw [union_swap]
  exact hI x (List.mem_reverse.mp hx) h2 h1

theorem staircase_swap {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsStaircase G A C B r) : IsStaircase G B C A r.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨stepConnected_swap h1, banister_swap h2, by simpa using h3⟩

theorem maximalStaircase_swap {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsMaximalStaircase G A C B r) : IsMaximalStaircase G B C A r.reverse := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨staircase_swap h1, fun ⟨A', C', B', r', hst, hBA, hAB, hCC, hss⟩ => h2 ?_⟩
  refine ⟨B', C', A', r'.reverse, staircase_swap hst, hAB, hBA, hCC, ?_⟩
  rw [union_swap A B C] at hss
  rw [union_swap A' B' C']
  exact hss

theorem major_swap {G : SimpleGraph V} {A C B : Set V} {r : List V} {v : V} :
    IsMajor G B C A r.reverse v ↔ IsMajor G A C B r v := by
  unfold IsMajor
  rw [union_swap]
  simp only [List.mem_reverse]
  tauto

/-! ## Right-sequences -/

theorem rs_singleton {G : SimpleGraph V} {A C B : Set V} {x : V} (hB : ∀ b ∈ B, G.Adj x b)
    (hnc : ∃ a ∈ A, ¬ G.Adj x a) (hna : ∃ a ∈ A, G.Adj x a) :
    SPGT.IsRightSequence G A C B [x] := by
  refine ⟨List.nodup_singleton x, fun y hy => by simp at hy; subst hy; exact hB, ?_, ?_⟩
  · intro i y hy hyA
    have : i = 0 ∧ y = x := by
      rcases i with _ | i <;> simp_all
    obtain ⟨-, rfl⟩ := this
    obtain ⟨a, ha, hna⟩ := hnc
    exact absurd (hyA a ha) hna
  · intro i y hy hyA
    have : i = 0 ∧ y = x := by
      rcases i with _ | i <;> simp_all
    obtain ⟨-, rfl⟩ := this
    obtain ⟨a, ha, hadj⟩ := hna
    exact absurd hadj (hyA a ha)

theorem getElem?_snoc {xs : List V} {v : V} {i : ℕ} :
    (xs ++ [v])[i]? = if i < xs.length then xs[i]? else if i = xs.length then some v else none := by
  split_ifs with h1 h2
  · exact List.getElem?_append_left h1
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_eq_none_iff.mpr]
    simp; omega

theorem mem_getElem? {xs : List V} {y : V} (h : y ∈ xs) : ∃ i, i < xs.length ∧ xs[i]? = some y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, List.getElem?_eq_getElem hi⟩

theorem rs_snoc {G : SimpleGraph V} {A C B : Set V} {xs : List V} {v : V}
    (hxs : SPGT.IsRightSequence G A C B xs) (hv : v ∉ xs) (hB : ∀ b ∈ B, G.Adj v b)
    (h2 : (∀ a ∈ A, G.Adj v a) → ∃ y ∈ xs, ¬ G.Adj v y)
    (h3 : (∀ a ∈ A, ¬ G.Adj v a) → ∃ (R : List V) (r : V), IsBanister G A C B R ∧
      R.head? = some r ∧ R.getLast? = some v ∧ ∃ y ∈ xs, ¬ G.Adj r y) :
    SPGT.IsRightSequence G A C B (xs ++ [v]) := by
  obtain ⟨hnd, hxB, hx2, hx3⟩ := hxs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    exact fun h => hv (h ▸ ha)
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hxB x hx
    · exact hB
  · intro i x hx hxA
    rw [getElem?_snoc] at hx
    split_ifs at hx with hi1 hi2
    · obtain ⟨h, y, hh, hy, hn⟩ := hx2 i x hx hxA
      exact ⟨h, y, hh, by rw [getElem?_snoc, if_pos (by omega)]; exact hy, hn⟩
    · cases hx
      obtain ⟨y, hy, hn⟩ := h2 hxA
      obtain ⟨h, hh, hyh⟩ := mem_getElem? hy
      exact ⟨h, y, by omega, by rw [getElem?_snoc, if_pos hh]; exact hyh, hn⟩
  · intro i x hx hxA
    rw [getElem?_snoc] at hx
    split_ifs at hx with hi1 hi2
    · obtain ⟨R, r, hR, hr, hl, h, y, hh, hy, hn⟩ := hx3 i x hx hxA
      exact ⟨R, r, hR, hr, hl, h, y, hh, by rw [getElem?_snoc, if_pos (by omega)]; exact hy, hn⟩
    · cases hx
      obtain ⟨R, r, hR, hr, hl, y, hy, hn⟩ := h3 hxA
      obtain ⟨h, hh, hyh⟩ := mem_getElem? hy
      exact ⟨R, r, hR, hr, hl, h, y, by omega, by rw [getElem?_snoc, if_pos hh]; exact hyh, hn⟩

theorem exists_max_rs [Fintype V] {G : SimpleGraph V} {A C B : Set V} {xs₀ : List V}
    (h : SPGT.IsRightSequence G A C B xs₀) :
    ∃ xs, SPGT.IsRightSequence G A C B xs ∧
      ∀ ys, SPGT.IsRightSequence G A C B ys → ys.length ≤ xs.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ xs, SPGT.IsRightSequence G A C B xs ∧ xs.length = n
  have hb : ∀ ys, SPGT.IsRightSequence G A C B ys → ys.length ≤ Fintype.card V :=
    fun ys hys => hys.1.length_le_card
  obtain ⟨xs, hxs, hlen⟩ := Nat.findGreatest_spec (P := P) (hb xs₀ h) ⟨xs₀, h, rfl⟩
  refine ⟨xs, hxs, fun ys hys => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (hb ys hys) ⟨ys, hys, rfl⟩

/-! ## Trajectories -/

theorem earliest_exists {G : SimpleGraph V} {xs : List V} {bound : ℕ} {v : V}
    (h : ∃ h y, h < bound ∧ xs[h]? = some y ∧ ¬ G.Adj v y) :
    ∃ h, SPGT.IsEarliestNonnbr G xs bound v h := by
  classical
  have h' : ∃ h, h < bound ∧ ∃ y, xs[h]? = some y ∧ ¬ G.Adj v y := by
    obtain ⟨h, y, hh, hy, hn⟩ := h
    exact ⟨h, hh, y, hy, hn⟩
  refine ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2, fun h'' hlt y hy => ?_⟩
  by_contra hn
  exact Nat.find_min h' hlt ⟨by have := (Nat.find_spec h').1; omega, y, hy, hn⟩

theorem member_traj_exists {G : SimpleGraph V} {A C B : Set V} {xs : List V}
    (hxs : SPGT.IsRightSequence G A C B xs) :
    ∀ (i : ℕ) (w : V), xs[i]? = some w → ∃ ws, SPGT.IsMemberTrajectory G A xs ws ∧ ws.head? = some w := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro w hw
    have hwx : w ∈ xs := List.mem_of_getElem? hw
    by_cases hA : ∀ a ∈ A, G.Adj w a
    · obtain ⟨h0, hE⟩ := earliest_exists (hxs.2.2.1 i w hw hA)
      obtain ⟨hlt, ⟨y, hy, hny⟩, hmin⟩ := hE
      obtain ⟨ws', ⟨hne, hsub, hlast, hcons⟩, hhd⟩ := ih h0 hlt y hy
      obtain ⟨u, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      refine ⟨w :: u :: t, ⟨by simp, ?_, ?_, ?_⟩, rfl⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hwx
        · exact hsub z (by simpa using hz)
      · intro z hz
        exact hlast z (by simpa [List.getLast?_cons_cons] using hz)
      · intro j a b ha hb
        rcases j with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
          subst ha; subst hb
          exact ⟨hA, i, h0, hw, ⟨hlt, ⟨u, hy, hny⟩, hmin⟩, hy⟩
        · exact hcons j a b (by simpa using ha) (by simpa using hb)
    · push Not at hA
      refine ⟨[w], ⟨by simp, fun z hz => by simp at hz; subst hz; exact hwx, ?_, ?_⟩, rfl⟩
      · intro z hz
        simp at hz; subst hz; exact hA
      · intro j a b ha hb
        simp at hb

theorem traj_exists {G : SimpleGraph V} {A C B : Set V} {xs : List V}
    (hxs : SPGT.IsRightSequence G A C B xs) {v : V} (hv : v ∉ xs) (hA : ∀ a ∈ A, G.Adj v a)
    (hnc : ∃ y ∈ xs, ¬ G.Adj v y) : ∃ ws, SPGT.IsTrajectory G A xs v ws := by
  obtain ⟨y, hy, hn⟩ := hnc
  obtain ⟨i, hi, hyi⟩ := mem_getElem? hy
  obtain ⟨h0, hE⟩ := earliest_exists (G := G) (xs := xs) (bound := xs.length) (v := v)
    ⟨i, y, hi, hyi, hn⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, xs[h0]? = some w₁ := ⟨_, List.getElem?_eq_getElem hE.1⟩
  obtain ⟨ws, hws, hhd⟩ := member_traj_exists hxs h0 w₁ hw₁
  exact ⟨ws, hv, hA, h0, w₁, hE, hw₁, hhd, hws⟩

theorem isInducedPath_of_lt {H : SimpleGraph V} {l : List V} (hne : l ≠ []) (hnd : l.Nodup)
    (h : ∀ (i j : ℕ) (x y : V), i < j → l[i]? = some x → l[j]? = some y → (H.Adj x y ↔ j = i + 1)) :
    IsInducedPath H l := by
  refine ⟨hne, hnd, fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
  simp only [List.get_eq_getElem]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)]
    omega
  · simp
  · rw [H.adj_comm, h j i _ _ hij (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi)]
    omega

theorem traj_step {G : SimpleGraph V} {A : Set V} {xs ws : List V} (hnd : xs.Nodup)
    (hm : SPGT.IsMemberTrajectory G A xs ws) {j : ℕ} {w w' : V} (hw : ws[j]? = some w)
    (hw' : ws[j + 1]? = some w') {i i' : ℕ} (hi : xs[i]? = some w) (hi' : xs[i']? = some w') :
    i' < i ∧ (∀ h' < i', ∀ y, xs[h']? = some y → G.Adj w y) ∧ ¬ G.Adj w w' := by
  obtain ⟨-, i0, h0, hxi0, ⟨hlt, ⟨y, hy, hny⟩, hmin⟩, hxh0⟩ := hm.2.2.2 j w w' hw hw'
  have e1 := nodup_idx hnd hi hxi0
  have e2 := nodup_idx hnd hi' hxh0
  subst e1; subst e2
  rw [hy] at hxh0
  cases hxh0
  exact ⟨hlt, hmin, hny⟩

theorem traj_desc {G : SimpleGraph V} {A : Set V} {xs ws : List V} (hnd : xs.Nodup)
    (hm : SPGT.IsMemberTrajectory G A xs ws) :
    ∀ (d j : ℕ) (w u : V) (i i'' : ℕ), ws[j]? = some w → ws[j + 1 + d]? = some u →
      xs[i]? = some w → xs[i'']? = some u → i'' < i := by
  intro d
  induction d with
  | zero =>
    intro j w u i i'' hw hu hi hi''
    exact (traj_step hnd hm hw hu hi hi'').1
  | succ d ih =>
    intro j w u i i'' hw hu hi hi''
    have hlt : j + 1 + d < ws.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1
      omega
    have hu' : ws[j + 1 + d]? = some (ws[j + 1 + d]) := List.getElem?_eq_getElem hlt
    obtain ⟨i', -, hi'⟩ := mem_getElem? (hm.2.1 _ (List.getElem_mem hlt))
    have h1 := ih j w _ i i' hw hu' hi hi'
    have h2 := (traj_step hnd hm hu' (by rw [show j + 1 + d + 1 = j + 1 + (d + 1) by omega]; exact hu)
      hi' hi'').1
    omega

theorem traj_antipath {G : SimpleGraph V} {A : Set V} {xs ws : List V} {v : V}
    (hnd : xs.Nodup) (ht : SPGT.IsTrajectory G A xs v ws) : IsInducedPath Gᶜ (v :: ws) := by
  obtain ⟨hv, -, h0, w₁, hE, hxw₁, hhd, hm⟩ := ht
  have hpos : ∀ u ∈ ws, ∃ i, i < xs.length ∧ xs[i]? = some u := fun u hu =>
    mem_getElem? (hm.2.1 u hu)
  have hws0 : ws[0]? = some w₁ := by rw [← List.head?_eq_getElem?]; exact hhd
  have hwsnd : ws.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj heq
    have hi : ws[i]? = some ws[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨p, -, hp⟩ := hpos _ (List.getElem_mem (show i < ws.length by omega))
    have hj' : ws[i + 1 + (j - i - 1)]? = some ws[i] := by
      rw [show i + 1 + (j - i - 1) = j by omega, ← heq, hi]
    have := traj_desc hnd hm (j - i - 1) i _ _ p p hi hj' hp hp
    omega
  have hvws : v ∉ ws := fun h => hv (hm.2.1 v h)
  refine isInducedPath_of_lt (by simp) (List.nodup_cons.mpr ⟨hvws, hwsnd⟩) ?_
  intro i j x y hij hx hy
  rw [SimpleGraph.compl_adj]
  rcases j with _ | j
  · omega
  rw [List.getElem?_cons_succ] at hy
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    have hyx : y ∈ xs := hm.2.1 y (List.mem_of_getElem? hy)
    have hne : v ≠ y := fun h => hv (h ▸ hyx)
    rcases j with _ | j
    · rw [hws0] at hy; cases hy
      obtain ⟨-, ⟨y', hy', hny'⟩, -⟩ := hE
      rw [hxw₁] at hy'; cases hy'
      simp [hne, hny']
    · obtain ⟨i'', -, hi''⟩ := hpos y (List.mem_of_getElem? hy)
      have := traj_desc hnd hm j 0 w₁ y h0 i'' hws0 (by rw [show 0 + 1 + j = j + 1 by omega]; exact hy)
        hxw₁ hi''
      have hadj := hE.2.2 i'' this y hi''
      simp only [hne, not_true_eq_false, hadj, not_true, and_false, false_iff]
      omega
  · rw [List.getElem?_cons_succ] at hx
    have hxy : x ≠ y := by
      intro h; subst h
      have := List.nodup_iff_getElem?_ne_getElem?.mp hwsnd i j (by omega)
        (List.getElem?_eq_some_iff.mp hy).1
      exact this (hx.trans hy.symm)
    obtain ⟨px, -, hpx⟩ := hpos x (List.mem_of_getElem? hx)
    obtain ⟨py, -, hpy⟩ := hpos y (List.mem_of_getElem? hy)
    by_cases hj : j = i + 1
    · subst hj
      have := (traj_step hnd hm hx hy hpx hpy).2.2
      simp [hxy, this]
    · have hlt : i + 1 < ws.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1
        omega
      have hw' : ws[i + 1]? = some ws[i + 1] := List.getElem?_eq_getElem hlt
      obtain ⟨pw, -, hpw⟩ := hpos _ (List.getElem_mem hlt)
      have h1 := traj_desc hnd hm (j - i - 2) (i + 1) _ y pw py hw'
        (by rw [show i + 1 + 1 + (j - i - 2) = j by omega]; exact hy) hpw hpy
      have hadj := (traj_step hnd hm hx hw' hpx hpw).2.1 py h1 y hpy
      simp only [hxy, ne_eq, not_false_eq_true, hadj, not_true_eq_false, and_false, false_iff]
      omega

/-! ## More path tools -/

theorem isInducedPath_take {H : SimpleGraph V} {l : List V} (h : IsInducedPath H l) {n : ℕ}
    (hn : 0 < n) : IsInducedPath H (l.take n) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · exact hne h0
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa using this

theorem isInducedPath_cons {H : SimpleGraph V} {l : List V} (h : IsInducedPath H l) {x : V}
    (hx : x ∉ l) (hadj : ∀ (i : ℕ) (y : V), l[i]? = some y → (H.Adj x y ↔ i = 0)) :
    IsInducedPath H (x :: l) := by
  refine isInducedPath_of_lt (by simp) (List.nodup_cons.mpr ⟨hx, h.2.1⟩) ?_
  intro i j a b hij ha hb
  rcases j with _ | j
  · omega
  rw [List.getElem?_cons_succ] at hb
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    rw [hadj j b hb]
    omega
  · rw [List.getElem?_cons_succ] at ha
    rw [isInducedPath_adj_iff h ha hb]
    omega

theorem ip3 {H : SimpleGraph V} {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hxz : ¬ H.Adj x z)
    (hne : x ≠ z) : IsInducedPath H [x, y, z] := by
  have h1 : x ≠ y := H.ne_of_adj hxy
  have h2 : y ≠ z := H.ne_of_adj hyz
  refine isInducedPath_of_lt (by simp) (by simp [h1, h2, hne]) ?_
  intro i j a b hij ha hb
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases j <;> interval_cases i <;> simp at ha hb <;> subst ha <;> subst hb <;>
    simp [hxy, hyz, hxz]

theorem ip4 {H : SimpleGraph V} {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hac : ¬ H.Adj a c) (had : ¬ H.Adj a d) (hbd : ¬ H.Adj b d) (n1 : a ≠ c) (n2 : a ≠ d)
    (n3 : b ≠ d) : IsInducedPath H [a, b, c, d] := by
  have m1 : a ≠ b := H.ne_of_adj hab
  have m2 : b ≠ c := H.ne_of_adj hbc
  have m3 : c ≠ d := H.ne_of_adj hcd
  refine isInducedPath_of_lt (by simp) (by simp [m1, m2, m3, n1, n2, n3]) ?_
  intro i j x y hij hx hy
  have hj : j < 4 := (List.getElem?_eq_some_iff.mp hy).1
  interval_cases j <;> interval_cases i <;> simp at hx hy <;> subst hx <;> subst hy <;>
    simp [hab, hbc, hcd, hac, had, hbd]

theorem interior_reverse {P : List V} : SPGT.Interior P.reverse = SPGT.Interior P := by
  ext v
  simp only [SPGT.Interior, Set.mem_ofPred_eq, List.length_reverse]
  constructor
  · rintro ⟨i, h0, h1, h⟩
    refine ⟨P.length - 1 - i, by omega, by omega, ?_⟩
    rw [List.getElem?_reverse (by omega)] at h
    exact h
  · rintro ⟨i, h0, h1, h⟩
    refine ⟨P.length - 1 - i, by omega, by omega, ?_⟩
    rw [List.getElem?_reverse (by omega), show P.length - 1 - (P.length - 1 - i) = i by omega]
    exact h

theorem pathVia_reverse {H : SimpleGraph V} {P : List V} {u v : V} {S : Set V}
    (h : SPGT.IsPathVia H P u v S) : SPGT.IsPathVia H P.reverse v u S := by
  obtain ⟨hP, hu, hv, hI⟩ := h
  exact ⟨isInducedPath_reverse hP, by rw [List.head?_reverse]; exact hv,
    by rw [List.getLast?_reverse]; exact hu, by rw [interior_reverse]; exact hI⟩

theorem ip_to_pathVia {H : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (h : SPGT.RR.IP H q ℓ) {u w : V}
    (h0 : q 0 = u) (hℓ : q ℓ = w) {S : Set V} (hS : ∀ t, 0 < t → t < ℓ → q t ∈ S) :
    SPGT.IsPathVia H ((List.range (ℓ + 1)).map q) u w S ∧
      ((List.range (ℓ + 1)).map q).length - 1 = ℓ := by
  refine ⟨⟨SPGT.RR.isInducedPath_of_IP h, ?_, ?_, ?_⟩, by simp⟩
  · rw [List.head?_eq_getElem?]; simp [h0]
  · rw [List.getLast?_eq_getElem?]; simp [hℓ]
  · rintro v ⟨i, hi0, hi1, hv⟩
    simp only [List.length_map, List.length_range] at hi1
    rw [List.getElem?_map, List.getElem?_range (by omega)] at hv
    simp only [Option.map_some, Option.some.injEq] at hv
    rw [← hv]
    exact hS i hi0 (by omega)

theorem exists_path_through [Fintype V] {H : SimpleGraph V} {S : Set V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, (SG H S).Reachable x y) {u w : V} (hu : u ∉ S) (hw : w ∉ S)
    (hne : u ≠ w) (hun : ∃ s ∈ S, H.Adj u s) (hwn : ∃ s ∈ S, H.Adj w s) :
    ∃ ℓ q, SPGT.RR.IP H q ℓ ∧ q 0 = u ∧ q ℓ = w ∧ ∀ t, 0 < t → t < ℓ → q t ∈ S := by
  classical
  let T : Finset V := Finset.univ.filter (fun x => x ∈ S ∨ x = u ∨ x = w)
  have hmT : ∀ x, x ∈ T ↔ x ∈ S ∨ x = u ∨ x = w := fun x => by simp [T]
  obtain ⟨s1, hs1, hus1⟩ := hun
  obtain ⟨s2, hs2, hws2⟩ := hwn
  have hle : SG H S ≤ SPGT.RR.Hgraph H T := by
    intro a b hab
    rw [SG_adj] at hab
    exact ⟨hab.1, (hmT a).mpr (Or.inl hab.2.1), (hmT b).mpr (Or.inl hab.2.2)⟩
  have hr : (SPGT.RR.Hgraph H T).Reachable u w := by
    refine (SimpleGraph.Adj.reachable (G := SPGT.RR.Hgraph H T)
      ⟨hus1, (hmT u).mpr (Or.inr (Or.inl rfl)), (hmT s1).mpr (Or.inl hs1)⟩).trans
      (((hS s1 hs1 s2 hs2).mono hle).trans (SimpleGraph.Adj.reachable
      ⟨hws2.symm, (hmT s2).mpr (Or.inl hs2), (hmT w).mpr (Or.inr (Or.inr rfl))⟩))
  obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ := SPGT.RR.exists_induced_path H T ((hmT u).mpr (Or.inr (Or.inl rfl)))
    ((hmT w).mpr (Or.inr (Or.inr rfl))) hr
  refine ⟨ℓ, q, hq, h0, hℓ, fun t ht0 htℓ => ?_⟩
  rcases (hmT (q t)).mp (hT t htℓ.le) with h | h | h
  · exact h
  · rw [← h0] at h
    exact absurd (hq.inj t 0 htℓ.le (by omega) h) (by omega)
  · rw [← hℓ] at h
    exact absurd (hq.inj t ℓ htℓ.le le_rfl h) (by omega)

theorem noOdd_of_berge {G : SimpleGraph V} (hG : IsBerge G) : SPGT.RR.NoOdd G := hG.1

theorem noOdd_compl_of_berge {G : SimpleGraph V} (hG : IsBerge G) : SPGT.RR.NoOdd Gᶜ := hG.2

theorem cadj {G : SimpleGraph V} {u v : V} : Gᶜ.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v :=
  SimpleGraph.compl_adj G u v

theorem ends_ne_of_odd {H : SimpleGraph V} {p : List V} (hp : IsInducedPath H p)
    (hodd : Odd (p.length - 1)) {u v : V} (hu : p.head? = some u) (hv : p.getLast? = some v) :
    u ≠ v := by
  intro huv
  subst huv
  have h0 : p[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hu
  have h1 : p[p.length - 1]? = some u := by rw [← List.getLast?_eq_getElem?]; exact hv
  have := nodup_idx hp.2.1 h0 h1
  obtain ⟨k, hk⟩ := hodd
  omega

theorem bsp_of_compl {G : SimpleGraph V}
    (h : StrongPerfectGraph.Main.AdmitsBalancedSkewPartition Gᶜ) :
    StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G := by
  obtain ⟨A, B, ⟨hd, hu, hA, hB⟩, hb1, hb2⟩ := h
  rw [compl_compl] at hB
  refine ⟨B, A, ⟨hd.symm, by rw [Set.union_comm]; exact hu, hB, hA⟩, ?_, ?_⟩
  · intro p u v hp hodd hpu hpv huA hvA hnadj hint
    have hne := ends_ne_of_odd hp hodd hpu hpv
    refine hb2 p u v (by rw [compl_compl]; exact hp) hodd hpu hpv huA hvA
      (cadj.mpr ⟨hne, hnadj⟩) hint
  · intro p u v hp hodd hpu hpv huB hvB hadj hint
    exact hb1 p u v hp hodd hpu hpv huB hvB (fun h => (cadj.mp h).2 hadj) hint

end SPGT.S13E


