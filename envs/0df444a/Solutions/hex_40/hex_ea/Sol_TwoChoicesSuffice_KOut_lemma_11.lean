-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T16:19:05.051998+00:00
-- url     : https://prove2.me/submissions/ff4dca42-9215-4819-a9cd-a50694d73fc5

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Theorems.hex_17.hex_49.Thm_TwoChoicesSuffice_KOut_lemma_2

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma mem_outcomes_iff_11 {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k → V) :
    σ ∈ outcomes G k ↔ ∀ v i, σ v i ∈ choiceSet G v := by
  unfold outcomes
  simp only [Fintype.mem_piFinset]

private lemma mem_bridges_iff_11 {V : Type*} [Fintype V] (H : SimpleGraph V) (e : Sym2 V) :
    e ∈ bridges H ↔ e ∈ H.edgeFinset ∧ H.IsBridge e := by
  unfold bridges
  rw [Finset.mem_filter]

private lemma mem_crossingEdges_iff_11 {V : Type*} [Fintype V] (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ crossingEdges G H ↔ e ∈ G.edgeFinset ∧ ∀ u w : V, e = s(u, w) → ¬ H.Reachable u w := by
  unfold crossingEdges
  rw [Finset.mem_filter]

private lemma reachable_leader_11 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

private lemma leader_congr_11 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      (Finset.univ.filter fun x => H.Reachable v x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hux => h.symm.trans hux, fun hvx => h.trans hvx⟩
  simp_rw [hset]

private lemma rankKey_le_leader_11 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    rw [haeq]; rfl
  rwa [htop]

private lemma leader_idempotent_11 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    leader w H (leader w H v) = leader w H v :=
  (leader_congr_11 w H (reachable_leader_11 w H v)).symm

private lemma compPotential_eq_sum_leaders_11 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (J : SimpleGraph V) :
    compPotential w J = ∑ v ∈ Finset.univ.filter (fun v => leader w J v = v), w v := by
  unfold compPotential
  rw [Subsingleton.elim
    (@SimpleGraph.instFintypeConnectedComponent V J (fun a b => Classical.propDecidable (a = b))
      inferInstance (fun a b => Classical.propDecidable (J.Adj a b)))
    inferInstance]
  refine Finset.sum_bij (fun (C : J.ConnectedComponent) _ => leader w J (Quot.out C)) ?_ ?_ ?_ ?_
  · intro C _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact leader_idempotent_11 w J (Quot.out C)
  · intro C₁ _ C₂ _ heq
    have hr₁ : J.connectedComponentMk (Quot.out C₁) = C₁ := Quot.out_eq C₁
    have hr₂ : J.connectedComponentMk (Quot.out C₂) = C₂ := Quot.out_eq C₂
    have h1 : J.Reachable (Quot.out C₁) (leader w J (Quot.out C₁)) :=
      reachable_leader_11 w J (Quot.out C₁)
    have h2 : J.Reachable (Quot.out C₂) (leader w J (Quot.out C₂)) :=
      reachable_leader_11 w J (Quot.out C₂)
    have h12 : J.Reachable (Quot.out C₁) (Quot.out C₂) := h1.trans (heq ▸ h2.symm)
    rw [← hr₁, ← hr₂]
    exact SimpleGraph.ConnectedComponent.eq.2 h12
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨J.connectedComponentMk v, Finset.mem_univ _, ?_⟩
    have hmk : J.Reachable (Quot.out (J.connectedComponentMk v)) v :=
      SimpleGraph.ConnectedComponent.eq.1 (Quot.out_eq (J.connectedComponentMk v))
    rw [leader_congr_11 w J hmk, hv]
  · intro C _
    have hmem : leader w J (Quot.out C) ∈ compVerts J C := by
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hout : J.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
      conv_rhs => rw [← hout]
      exact SimpleGraph.ConnectedComponent.eq.2 (reachable_leader_11 w J (Quot.out C)).symm
    apply le_antisymm
    · refine Finset.sup_le fun u hu => ?_
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hr : J.Reachable (Quot.out C) u := by
        have hout : J.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
        rw [← hout] at hu
        exact SimpleGraph.ConnectedComponent.eq.1 hu.symm
      have hle := rankKey_le_leader_11 w J hr
      exact (Prod.Lex.le_iff.1 hle).elim le_of_lt (fun h => le_of_eq h.1)
    · exact Finset.le_sup hmem

private lemma augTwoOut_le_prefix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) (σ : V → Fin k → V) :
    augTwoOut G σ ≤ prefixGraph G σ k := by
  unfold augTwoOut augment
  refine sup_le ?_ ?_
  · intro a b hab
    rcases hab with ⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · exact ⟨hadjG, Or.inl ⟨i, lt_of_lt_of_le hi (by omega), heq⟩⟩
    · exact ⟨hadjG, Or.inr ⟨i, lt_of_lt_of_le hi (by omega), heq⟩⟩
  · intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab with ⟨⟨v, _, hadjG, _, heq⟩, _⟩
    have h2 : 2 < k := by omega
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadjG, Or.inl ⟨⟨2, h2⟩, h2, by simp [thirdChoice, h2]⟩⟩
    · exact ⟨hadjG.symm, Or.inr ⟨⟨2, h2⟩, h2, by simp [thirdChoice, h2]⟩⟩

private lemma prefixGraph_le_G {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (σ : V → Fin k → V) (r : ℕ) :
    prefixGraph G σ r ≤ G :=
  fun _ _ h => h.1

private lemma designated_of_edge {V : Type*} [LinearOrder V] (w : V → ℕ)
    {e : Sym2 V} (hne : ¬ e.IsDiag) :
    ∃! p : V × V, e = s(p.1, p.2) ∧ rankKey w p.1 < rankKey w p.2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hne
    have hrank_ne : rankKey w a ≠ rankKey w b := fun h =>
      hab (congr_arg (fun x => (ofLex x).2) h)
    rcases lt_trichotomy (rankKey w a) (rankKey w b) with hlt | heq | hgt
    · refine ⟨(a, b), ⟨rfl, hlt⟩, ?_⟩
      rintro ⟨c, d⟩ ⟨hcd, hcd_lt⟩
      rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hcd_lt (lt_asymm hlt)
    · exact absurd heq hrank_ne
    · refine ⟨(b, a), ⟨Sym2.eq_swap, hgt⟩, ?_⟩
      rintro ⟨c, d⟩ ⟨hcd, hcd_lt⟩
      rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hcd_lt (lt_asymm hgt)
      · rfl

private lemma nonisolated_choiceSet {V : Type*} [Fintype V] (G : SimpleGraph V) {v u : V}
    (hadj : G.Adj v u) :
    choiceSet G v = Finset.univ.filter (G.Adj v) ∧ (choiceSet G v).card = G.degree v := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩⟩
  have hcs : choiceSet G v = Finset.univ.filter (G.Adj v) := by
    unfold choiceSet; rw [if_pos hne]
  have hcard : (choiceSet G v).card = G.degree v := by
    rw [hcs, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  exact ⟨hcs, hcard⟩

private lemma not_leader_aug_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) (t : V → V) (w : V → ℕ)
    {v : V} (hvL : leader w H v = v) (hnot : leader w (augment w G H t) v ≠ v) :
    G.Adj v (t v) ∧ CompLower w H v (t v) := by
  by_contra hbad
  apply hnot
  set J := augment w G H t
  let step : V → V := fun a =>
    if G.Adj a (t a) ∧ CompLower w H a (t a) then leader w H (t a) else a
  have hstep_le : ∀ a, rankKey w a ≤ rankKey w (step a) := by
    intro a
    dsimp only [step]
    split_ifs with h
    · exact le_of_lt (lt_of_le_of_lt (rankKey_le_leader_11 w H (SimpleGraph.Reachable.refl a)) h.2)
    · exact le_rfl
  have hstep_iter_le : ∀ k a, rankKey w a ≤ rankKey w (step^[k] a) := by
    intro k a
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact le_trans (hstep_le a) (ih (step a))
  let T : Set V := {z | ∃ k : ℕ, step^[k] (leader w H z) = v}
  have hvT : v ∈ T := ⟨0, by simp [hvL]⟩
  have hT_closed : ∀ {x y : V}, x ∈ T → J.Adj x y → y ∈ T := by
    intro x y hx hxy
    rcases hx with ⟨k, hk⟩
    rcases hxy with hH | hAug
    · refine ⟨k, ?_⟩
      rwa [leader_congr_11 w H (SimpleGraph.Adj.reachable hH).symm]
    · rw [SimpleGraph.fromEdgeSet_adj] at hAug
      rcases hAug with ⟨⟨u, huL, hadj, hcl, heq⟩, _⟩
      rcases Sym2.eq_iff.1 heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hk0 : k ≠ 0 := by
          rintro rfl
          simp only [Function.iterate_zero_apply] at hk
          rw [hx, huL] at hk
          subst hk
          exact hbad ⟨hadj, hcl⟩
        refine ⟨k - 1, ?_⟩
        have hstep_u : step u = leader w H (t u) := by
          dsimp only [step]; rw [if_pos ⟨hadj, hcl⟩]
        rw [hy, ← hstep_u, ← Function.iterate_succ_apply step (k - 1) u,
          show (k - 1).succ = k by omega]
        rwa [← huL, ← hx]
      · refine ⟨k + 1, ?_⟩
        have hlead_y : leader w H y = u := by
          rw [hy, huL]
        have hstep_u : step u = leader w H (t u) := by
          dsimp only [step]; rw [if_pos ⟨hadj, hcl⟩]
        rw [hlead_y, Function.iterate_succ_apply, hstep_u, ← hx]
        exact hk
  have hreach_T : ∀ {z : V}, J.Reachable v z → z ∈ T := by
    intro z hz
    obtain ⟨q⟩ := hz
    have hgen : ∀ {a b : V} (q : J.Walk a b), a ∈ T → b ∈ T := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hT_closed ha hadj)
    exact hgen q hvT
  have hle : rankKey w v ≤ rankKey w (leader w J v) :=
    rankKey_le_leader_11 w J (SimpleGraph.Reachable.refl v)
  have hge : rankKey w (leader w J v) ≤ rankKey w v := by
    obtain ⟨k, hk⟩ := hreach_T (reachable_leader_11 w J v)
    have h1 := rankKey_le_leader_11 w H (SimpleGraph.Reachable.refl (leader w J v))
    have h2 := hstep_iter_le k (leader w H (leader w J v))
    rw [hk] at h2
    exact le_trans h1 h2
  exact congr_arg (fun x => (ofLex x).2) (le_antisymm hge hle)

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ)
    (hk : 3 ≤ k) :
    ((k : ℝ) - 2) * kOutExpect G k (fun σ => (crossingCount G (prefixGraph G σ k) : ℝ)) ≤
      3 * kOutExpect G k (fun σ => (degPotential G (augTwoOut G σ) : ℝ)) := by
  by_cases hV : IsEmpty V
  · have hzero : ∀ (H : SimpleGraph V), crossingCount G H = 0 := by
      intro H
      rw [crossingCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a _ => exact hV.elim a
    simp [kOutExpect, hzero]
    positivity
  have : Nonempty V := not_isEmpty_iff.1 hV
  have : NeZero k := ⟨by omega⟩
  set w : V → ℕ := fun x => G.degree x
  have hdesig : ∀ e ∈ G.edgeFinset,
      ∃! p : V × V, e = s(p.1, p.2) ∧ rankKey w p.1 < rankKey w p.2 := by
    intro e he
    refine designated_of_edge w ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj he
  let getDesig : ∀ {e}, e ∈ G.edgeFinset → {p : V × V // e = s(p.1, p.2) ∧ rankKey w p.1 < rankKey w p.2} :=
    fun he => ⟨Classical.choose (hdesig _ he), (Classical.choose_spec (hdesig _ he)).1⟩
  let etaSet (σ : V → Fin k → V) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ k)).filter fun e =>
      if he : e ∈ G.edgeFinset then leader w (augTwoOut G σ) (getDesig he).1.1 = (getDesig he).1.1 else False
  let Fwd1Set (σ : V → Fin k → V) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ k)).filter fun e =>
      if he : e ∈ G.edgeFinset then leader w (augTwoOut G σ) (getDesig he).1.1 ≠ (getDesig he).1.1 else False
  let Fwd1 : Finset (Σ _ : V → Fin k → V, Sym2 V) :=
    (outcomes G k).sigma Fwd1Set
  let Fwd2 : Finset (Σ _ : V → Fin k → V, Sym2 V × Fin k) :=
    (outcomes G k).sigma fun σ =>
      crossingEdges G (prefixGraph G σ k) ×ˢ (Finset.univ.filter fun p : Fin k => 3 ≤ p.val)
  have hFwd_sum : Fwd1.card + Fwd2.card + ∑ σ ∈ outcomes G k, (etaSet σ).card =
      (k - 2) * ∑ σ ∈ outcomes G k, crossingCount G (prefixGraph G σ k) := by
    have h1 : Fwd1.card + ∑ σ ∈ outcomes G k, (etaSet σ).card =
        ∑ σ ∈ outcomes G k, crossingCount G (prefixGraph G σ k) := by
      rw [Finset.card_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Fwd1Set, etaSet, Finset.mem_filter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro he
          have heG : e ∈ G.edgeFinset := (mem_crossingEdges_iff_11 G (prefixGraph G σ k) e).1 he |>.1
          by_cases hL : leader w (augTwoOut G σ) (getDesig heG).1.1 = (getDesig heG).1.1
          · exact Or.inr ⟨he, by simp [heG, hL]⟩
          · exact Or.inl ⟨he, by simp [heG, hL]⟩
      · rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Fwd1Set, etaSet, Finset.mem_filter] at he1 he2
        split_ifs at he1 he2
        · exact he1.2 he2.2
        · exact he1.2
    have h2 : Fwd2.card = (k - 3) * ∑ σ ∈ outcomes G k, crossingCount G (prefixGraph G σ k) := by
      rw [Finset.card_sigma]
      have hterm : ∀ σ ∈ outcomes G k,
          (crossingEdges G (prefixGraph G σ k) ×ˢ
            (Finset.univ.filter fun p : Fin k => 3 ≤ p.val)).card =
            (k - 3) * crossingCount G (prefixGraph G σ k) := by
        intro σ _
        rw [Finset.card_product, mul_comm]
        congr 1
        have hflt : (Finset.univ.filter fun p : Fin k => 3 ≤ p.val).card = k - 3 := by
          have hbij : (Finset.univ.filter fun p : Fin k => 3 ≤ p.val).card = (Finset.Ico 3 k).card := by
            refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact Finset.mem_Ico.2 ⟨hp, p.isLt⟩
            · intro _ _ _ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        exact hflt
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    conv_lhs => rw [add_right_comm, h1, h2]
    conv_lhs => arg 1; rw [← one_mul (∑ σ ∈ outcomes G k, crossingCount G (prefixGraph G σ k))]
    rw [← add_mul]
    congr 1
    omega
  have heta_le : ∀ σ ∈ outcomes G k, (etaSet σ).card ≤ degPotential G (augTwoOut G σ) := by
    intro σ _
    unfold degPotential
    rw [compPotential_eq_sum_leaders_11 w (augTwoOut G σ)]
    let L := Finset.univ.filter fun v => leader w (augTwoOut G σ) v = v
    have hdeg_sum : ∑ v ∈ L, w v = (L.sigma fun v => Finset.univ.filter (G.Adj v)).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [w]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg_sum]
    refine Finset.card_le_card_of_injOn
      (fun e => if he : e ∈ G.edgeFinset then ⟨(getDesig he).1.1, (getDesig he).1.2⟩
        else ⟨Classical.arbitrary V, Classical.arbitrary V⟩) ?_ ?_
    · intro e he_mem
      simp only [etaSet, Finset.mem_coe, Finset.mem_filter] at he_mem
      have heG : e ∈ G.edgeFinset :=
        (mem_crossingEdges_iff_11 G (prefixGraph G σ k) e).1 he_mem.1 |>.1
      dsimp only
      rw [dif_pos heG]
      have hL : leader w (augTwoOut G σ) (getDesig heG).1.1 = (getDesig heG).1.1 := by
        simpa [heG] using he_mem.2
      have hadj : G.Adj (getDesig heG).1.1 (getDesig heG).1.2 := by
        have h := heG
        rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h
        exact h
      simp only [Finset.mem_coe, Finset.mem_sigma, L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hL, hadj⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [etaSet, Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      have heG₁ : e₁ ∈ G.edgeFinset :=
        (mem_crossingEdges_iff_11 G (prefixGraph G σ k) e₁).1 he₁.1 |>.1
      have heG₂ : e₂ ∈ G.edgeFinset :=
        (mem_crossingEdges_iff_11 G (prefixGraph G σ k) e₂).1 he₂.1 |>.1
      dsimp only at heq
      rw [dif_pos heG₁, dif_pos heG₂] at heq
      have h1 := Sigma.ext_iff.1 heq
      have hu1 : (getDesig heG₁).1.1 = (getDesig heG₂).1.1 := h1.1
      have hu2 : (getDesig heG₁).1.2 = (getDesig heG₂).1.2 := eq_of_heq h1.2
      rw [(getDesig heG₁).2.1, (getDesig heG₂).2.1, hu1, hu2]
  -- Now define Target for Fwd1 ⊕ Fwd2
  let Target := (outcomes G k).sigma fun σ' =>
    ((bridges (prefixGraph G σ' k)).filter fun e => e ∉ (augTwoOut G σ').edgeFinset).sigma fun e =>
      (Finset.univ : Finset (Fin 2)) ×ˢ (if he : e ∈ G.edgeFinset then choiceSet G (getDesig he).1.1 else ∅)
  have hTarget_le : Target.card ≤ 2 * ∑ σ' ∈ outcomes G k, degPotential G (augTwoOut G σ') := by
    rw [Finset.card_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ' _ => ?_
    rw [Finset.card_sigma]
    have hterm : ∀ e ∈ (bridges (prefixGraph G σ' k)).filter (fun e => e ∉ (augTwoOut G σ').edgeFinset),
        ((Finset.univ : Finset (Fin 2)) ×ˢ
          (if he : e ∈ G.edgeFinset then choiceSet G (getDesig he).1.1 else ∅)).card ≤
          2 * minDegree G e := by
      intro e he_br
      simp only [Finset.mem_filter, bridges] at he_br
      have heH : e ∈ (prefixGraph G σ' k).edgeFinset := he_br.1.1
      have heG : e ∈ G.edgeFinset :=
        SimpleGraph.edgeFinset_mono (prefixGraph_le_G G σ' k) heH
      rw [dif_pos heG, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hadj : G.Adj (getDesig heG).1.1 (getDesig heG).1.2 := by
        have h := heG
        rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h
        exact h
      rw [(nonisolated_choiceSet G hadj).2]
      have hmin : G.degree (getDesig heG).1.1 = minDegree G e := by
        conv_rhs => rw [(getDesig heG).2.1]
        simp only [minDegree, Sym2.lift_mk]
        have hlt := (getDesig heG).2.2
        have hle : G.degree (getDesig heG).1.1 ≤ G.degree (getDesig heG).1.2 :=
          (Prod.Lex.lt_iff.1 hlt).elim le_of_lt (fun h => le_of_eq h.1)
        exact (min_eq_left hle).symm
      rw [hmin]
    calc ∑ e ∈ (bridges (prefixGraph G σ' k)).filter (fun e => e ∉ (augTwoOut G σ').edgeFinset),
            ((Finset.univ : Finset (Fin 2)) ×ˢ
              (if he : e ∈ G.edgeFinset then choiceSet G (getDesig he).1.1 else ∅)).card
        ≤ ∑ e ∈ (bridges (prefixGraph G σ' k)).filter (fun e => e ∉ (augTwoOut G σ').edgeFinset),
            2 * minDegree G e := Finset.sum_le_sum hterm
      _ = 2 * bridgePotential G (augTwoOut G σ') (prefixGraph G σ' k) := by
            unfold bridgePotential
            rw [← Finset.mul_sum]
            apply congr_arg (2 * ·)
            refine Finset.sum_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
            · intro e he
              simp only [Finset.mem_filter] at he ⊢
              exact ⟨by convert he.1 using 1, he.2⟩
            · intro e he
              simp only [Finset.mem_filter] at he ⊢
              exact ⟨e, ⟨by convert he.1 using 1, he.2⟩, rfl⟩
      _ ≤ 2 * degPotential G (augTwoOut G σ') := by
            gcongr
            exact TwoChoicesSuffice.KOut.lemma_2 G (augTwoOut G σ') (prefixGraph G σ' k)
              (augTwoOut_le_prefix G hk σ') (prefixGraph_le_G G σ' k)
  -- Map `Fwd1 ⊕ Fwd2` injectively into `Target`
  have hFwd_le : Fwd1.card + Fwd2.card ≤ Target.card := by
    have hdisj_sum : (Fwd1.disjSum Fwd2).card = Fwd1.card + Fwd2.card := Finset.card_disjSum _ _
    rw [← hdisj_sum]
    let f : (Σ _ : V → Fin k → V, Sym2 V) ⊕ (Σ _ : V → Fin k → V, Sym2 V × Fin k) →
        Σ _ : V → Fin k → V, Σ _ : Sym2 V, Fin 2 × V := fun x =>
      match x with
      | Sum.inl ⟨σ, e⟩ =>
        if heG : e ∈ G.edgeFinset then
          let v := (getDesig heG).1.1
          let u := (getDesig heG).1.2
          let p2 : Fin k := ⟨2, by omega⟩
          if leader w (prefixGraph G σ 2) v = v then
            let σ' := Function.update σ v fun i =>
              if i = 0 then σ v p2 else if i = p2 then u else σ v i
            ⟨σ', ⟨e, (1, σ v 0)⟩⟩
          else
            let σ' := Function.update σ v (Function.update (σ v) p2 u)
            ⟨σ', ⟨e, (0, σ v p2)⟩⟩
        else ⟨σ, ⟨e, (0, Classical.arbitrary V)⟩⟩
      | Sum.inr ⟨σ, (e, p)⟩ =>
        if heG : e ∈ G.edgeFinset then
          let v := (getDesig heG).1.1
          let u := (getDesig heG).1.2
          let σ' := Function.update σ v (Function.update (σ v) p u)
          ⟨σ', ⟨e, (0, σ v p)⟩⟩
        else ⟨σ, ⟨e, (0, Classical.arbitrary V)⟩⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      rcases x with ⟨σ, e⟩ | ⟨σ, e, p⟩
      · have hx1 : ⟨σ, e⟩ ∈ Fwd1 := by simpa using hx
        have hσ : σ ∈ outcomes G k := (Finset.mem_sigma.1 hx1).1
        have he1 : e ∈ Fwd1Set σ := (Finset.mem_sigma.1 hx1).2
        have hcross : e ∈ crossingEdges G (prefixGraph G σ k) := (Finset.mem_filter.1 he1).1
        have heG : e ∈ G.edgeFinset := (mem_crossingEdges_iff_11 G _ e).1 hcross |>.1
        have hnot_aug : leader w (augTwoOut G σ) (getDesig heG).1.1 ≠ (getDesig heG).1.1 := by
          have := (Finset.mem_filter.1 he1).2
          simpa [heG] using this
        set v := (getDesig heG).1.1
        set u := (getDesig heG).1.2
        set p2 : Fin k := ⟨2, by omega⟩
        have hadjG : G.Adj v u := by
          have h := heG; rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h; exact h
        have hsep : ¬ (prefixGraph G σ k).Reachable v u :=
          (mem_crossingEdges_iff_11 G _ e).1 hcross |>.2 v u (getDesig heG).2.1
        have hu_cs : u ∈ choiceSet G v := (nonisolated_choiceSet G hadjG).1 ▸
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjG⟩
        have h0_cs : σ v 0 ∈ choiceSet G v := (mem_outcomes_iff_11 G k σ).1 hσ v 0
        have hp2_cs : σ v p2 ∈ choiceSet G v := (mem_outcomes_iff_11 G k σ).1 hσ v p2
        dsimp only [f]
        rw [dif_pos heG]
        by_cases hL2 : leader w (prefixGraph G σ 2) v = v
        · rw [if_pos hL2]
          set σ' := Function.update σ v fun i =>
            if i = 0 then σ v p2 else if i = p2 then u else σ v i
          have hσ' : σ' ∈ outcomes G k := by
            rw [mem_outcomes_iff_11] at hσ ⊢
            intro a i
            by_cases hav : a = v
            · subst hav; dsimp only [σ']; rw [Function.update_self]
              split_ifs <;> [exact hp2_cs; exact hu_cs; exact hσ _ _]
            · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
          have hsub : (prefixGraph G σ' k).deleteEdges {e} ≤ prefixGraph G σ k := by
            intro a b hab
            rw [SimpleGraph.deleteEdges_adj] at hab
            rcases hab with ⟨⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
            · by_cases hav : a = v
              · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
                split_ifs at heq with hi0 hip2
                · exact ⟨hadj_ab, Or.inl ⟨p2, p2.isLt, heq⟩⟩
                · exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq]; exact rfl
                · exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
              · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
                exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
            · by_cases hbv : b = v
              · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
                split_ifs at heq with hi0 hip2
                · exact ⟨hadj_ab, Or.inr ⟨p2, p2.isLt, heq⟩⟩
                · exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq, Sym2.eq_swap]; exact rfl
                · exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
              · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
                exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
          have he_in_Hk : e ∈ (prefixGraph G σ' k).edgeFinset := by
            rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset]
            refine ⟨hadjG, Or.inl ⟨p2, p2.isLt, ?_⟩⟩
            dsimp only [σ', v, u]; rw [Function.update_self]
            have hne0 : p2 ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [p2] at this
            simp [hne0]
          have hbr : (prefixGraph G σ' k).IsBridge e := by
            rw [(getDesig heG).2.1, SimpleGraph.isBridge_iff]
            intro hr; rw [← (getDesig heG).2.1] at hr; exact hsep (hr.mono hsub)
          -- Show `e ∉ (augTwoOut G σ').edgeFinset`
          have haug_prop : G.Adj v (σ v p2) ∧ CompLower w (prefixGraph G σ 2) v (σ v p2) := by
            have h := not_leader_aug_iff G (prefixGraph G σ 2) (thirdChoice σ) w hL2 hnot_aug
            simpa [thirdChoice, show 2 < k by omega, p2] using h
          have hnot_L2' : leader w (prefixGraph G σ' 2) v ≠ v := by
            -- In `H^2(σ')`, `v` is adjacent to `f₃ = σ v p2`, and `f₃`'s component in `H^2(σ)`
            -- is preserved in `H^2(σ')` because it doesn't contain `v`!
            intro hL2'
            have hf3_reach : (prefixGraph G σ' 2).Reachable v (σ v p2) := by
              refine SimpleGraph.Adj.reachable ⟨haug_prop.1, Or.inl ⟨0, by simp, ?_⟩⟩
              dsimp only [σ']; rw [Function.update_self]; simp
            have hD_reach : (prefixGraph G σ' 2).Reachable (σ v p2)
                (leader w (prefixGraph G σ 2) (σ v p2)) := by
              have hsep_f3 : ¬ (prefixGraph G σ 2).Reachable v (σ v p2) := by
                intro hr
                have hcl := haug_prop.2
                unfold CompLower at hcl
                rw [leader_congr_11 w (prefixGraph G σ 2) hr] at hcl
                exact lt_irrefl _ hcl
              obtain ⟨q⟩ := reachable_leader_11 w (prefixGraph G σ 2) (σ v p2)
              have hq_gen : ∀ {a b : V} (q : (prefixGraph G σ 2).Walk a b),
                  (prefixGraph G σ 2).Reachable (σ v p2) a →
                  (prefixGraph G σ' 2).Reachable a b := by
                intro a b q ha
                induction q with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x y z hadj q' ih =>
                  have hxb : (prefixGraph G σ 2).Reachable (σ v p2) y :=
                    ha.trans (SimpleGraph.Adj.reachable hadj)
                  have hxv : x ≠ v := fun h => hsep_f3 (h ▸ ha.symm)
                  have hyv : y ≠ v := fun h => hsep_f3 (h ▸ hxb.symm)
                  have hadj' : (prefixGraph G σ' 2).Adj x y := by
                    rcases hadj with ⟨hadjG_xy, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
                    · exact ⟨hadjG_xy, Or.inl ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hxv]; exact heq⟩⟩
                    · exact ⟨hadjG_xy, Or.inr ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hyv]; exact heq⟩⟩
                  exact (SimpleGraph.Adj.reachable hadj').trans (ih hxb)
              exact hq_gen q (SimpleGraph.Reachable.refl _)
            have hle := rankKey_le_leader_11 w (prefixGraph G σ' 2) (hf3_reach.trans hD_reach)
            rw [hL2'] at hle
            have hcl := haug_prop.2
            unfold CompLower at hcl
            rw [hL2] at hcl
            exact not_lt_of_ge hle hcl
          have hnot_aug' : e ∉ (augTwoOut G σ').edgeFinset := by
            rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset]
            unfold augTwoOut augment
            intro hmem
            rcases hmem with hH2 | hAug
            · rcases hH2 with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · have hip2 : i ≠ p2 := fun h => by subst h; simp [p2] at hi
                have hσ'_v : σ' v i = σ v (if i = 0 then p2 else i) := by
                  dsimp only [σ']; rw [Function.update_self]; simp [hip2]; split_ifs <;> rfl
                rw [hσ'_v] at heq
                exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inl
                  ⟨if i = 0 then p2 else i, by split_ifs <;> [exact p2.isLt; exact lt_of_lt_of_le hi (by omega)], heq⟩⟩)
              · have huv_ne : u ≠ v := (G.ne_of_adj hadjG).symm
                have hσ'_u : σ' u i = σ u i := by dsimp only [σ']; rw [Function.update_of_ne huv_ne]
                rw [hσ'_u] at heq
                exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inr ⟨i, lt_of_lt_of_le hi (by omega), heq⟩⟩)
            · rw [SimpleGraph.fromEdgeSet_adj] at hAug
              rcases hAug with ⟨⟨x, hxL, _, _, heq⟩, _⟩
              rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨hx_eq, rfl⟩
              · exact hnot_L2' hxL
              · have htu : thirdChoice σ' u = σ u p2 := by
                  simp [thirdChoice, show 2 < k by omega, σ', Function.update_of_ne (G.ne_of_adj hadjG).symm, p2]
                rw [htu] at hx_eq
                exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inr ⟨p2, p2.isLt, hx_eq.symm⟩⟩)
          simp only [Target, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨hσ', ⟨(mem_bridges_iff_11 _ _).2 ⟨he_in_Hk, hbr⟩, hnot_aug'⟩, ?_⟩
          rw [dif_pos heG]; exact h0_cs
        · rw [if_neg hL2]
          set σ' := Function.update σ v (Function.update (σ v) p2 u)
          have hσ' : σ' ∈ outcomes G k := by
            rw [mem_outcomes_iff_11] at hσ ⊢
            intro a i
            by_cases hav : a = v
            · subst hav; dsimp only [σ']; rw [Function.update_self]
              by_cases hip : i = p2
              · subst hip; simpa using hu_cs
              · rw [Function.update_of_ne hip]; exact hσ _ _
            · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
          have hsub : (prefixGraph G σ' k).deleteEdges {e} ≤ prefixGraph G σ k := by
            intro a b hab
            rw [SimpleGraph.deleteEdges_adj] at hab
            rcases hab with ⟨⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
            · by_cases hav : a = v
              · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
                by_cases hip : i = p2
                · subst hip; simp at heq; exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq]; exact rfl
                · rw [Function.update_of_ne hip] at heq; exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
              · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
                exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
            · by_cases hbv : b = v
              · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
                by_cases hip : i = p2
                · subst hip; simp at heq; exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq, Sym2.eq_swap]; exact rfl
                · rw [Function.update_of_ne hip] at heq; exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
              · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
                exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
          have he_in_Hk : e ∈ (prefixGraph G σ' k).edgeFinset := by
            rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset]
            exact ⟨hadjG, Or.inl ⟨p2, p2.isLt, by dsimp only [σ', v, u]; simp⟩⟩
          have hbr : (prefixGraph G σ' k).IsBridge e := by
            rw [(getDesig heG).2.1, SimpleGraph.isBridge_iff]
            intro hr; rw [← (getDesig heG).2.1] at hr; exact hsep (hr.mono hsub)
          have hH2_eq : prefixGraph G σ' 2 = prefixGraph G σ 2 := by
            ext a b
            simp only [prefixGraph, choiceGraph]
            have hne_i : ∀ (i : Fin k), i.val < 2 → i ≠ p2 := fun i hi heq => by
              subst heq; simp [p2] at hi
            constructor
            · rintro ⟨hG_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · refine ⟨hG_ab, Or.inl ⟨i, hi, ?_⟩⟩
                by_cases hav : a = v
                · subst hav; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hav] using heq
              · refine ⟨hG_ab, Or.inr ⟨i, hi, ?_⟩⟩
                by_cases hbv : b = v
                · subst hbv; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hbv] using heq
            · rintro ⟨hG_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · refine ⟨hG_ab, Or.inl ⟨i, hi, ?_⟩⟩
                by_cases hav : a = v
                · subst hav; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hav] using heq
              · refine ⟨hG_ab, Or.inr ⟨i, hi, ?_⟩⟩
                by_cases hbv : b = v
                · subst hbv; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hbv] using heq
          have hnot_aug' : e ∉ (augTwoOut G σ').edgeFinset := by
            rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset]
            unfold augTwoOut augment
            rw [hH2_eq]
            intro hmem
            rcases hmem with hH2 | hAug
            · rcases hH2 with ⟨hG_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · exact hsep (SimpleGraph.Adj.reachable ⟨hG_ab, Or.inl ⟨i, lt_of_lt_of_le hi (by omega), heq⟩⟩)
              · exact hsep (SimpleGraph.Adj.reachable ⟨hG_ab, Or.inr ⟨i, lt_of_lt_of_le hi (by omega), heq⟩⟩)
            · rw [SimpleGraph.fromEdgeSet_adj] at hAug
              rcases hAug with ⟨⟨x, hxL, _, _, heq⟩, _⟩
              rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨hx_eq, rfl⟩
              · exact hL2 hxL
              · have htu : thirdChoice σ' u = σ u p2 := by
                  simp [thirdChoice, show 2 < k by omega, σ', Function.update_of_ne (G.ne_of_adj hadjG).symm, p2]
                rw [htu] at hx_eq
                exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inr ⟨p2, p2.isLt, hx_eq.symm⟩⟩)
          simp only [Target, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨hσ', ⟨(mem_bridges_iff_11 _ _).2 ⟨he_in_Hk, hbr⟩, hnot_aug'⟩, ?_⟩
          rw [dif_pos heG]; exact hp2_cs
      · have hx2 : ⟨σ, (e, p)⟩ ∈ Fwd2 := by simpa using hx
        have hσ : σ ∈ outcomes G k := (Finset.mem_sigma.1 hx2).1
        have hmem2 := Finset.mem_product.1 (Finset.mem_sigma.1 hx2).2
        have hcross : e ∈ crossingEdges G (prefixGraph G σ k) := hmem2.1
        have hp3 : 3 ≤ p.val := (Finset.mem_filter.1 hmem2.2).2
        have heG : e ∈ G.edgeFinset := (mem_crossingEdges_iff_11 G _ e).1 hcross |>.1
        set v := (getDesig heG).1.1
        set u := (getDesig heG).1.2
        have hadjG : G.Adj v u := by
          have h := heG; rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h; exact h
        have hsep : ¬ (prefixGraph G σ k).Reachable v u :=
          (mem_crossingEdges_iff_11 G _ e).1 hcross |>.2 v u (getDesig heG).2.1
        have hu_cs : u ∈ choiceSet G v := (nonisolated_choiceSet G hadjG).1 ▸
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hadjG⟩
        have hp_cs : σ v p ∈ choiceSet G v := (mem_outcomes_iff_11 G k σ).1 hσ v p
        dsimp only [f]
        rw [dif_pos heG]
        set σ' := Function.update σ v (Function.update (σ v) p u)
        have hσ' : σ' ∈ outcomes G k := by
          rw [mem_outcomes_iff_11] at hσ ⊢
          intro a i
          by_cases hav : a = v
          · subst hav; dsimp only [σ']; rw [Function.update_self]
            by_cases hip : i = p
            · subst hip; simpa using hu_cs
            · rw [Function.update_of_ne hip]; exact hσ _ _
          · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
        have hsub : (prefixGraph G σ' k).deleteEdges {e} ≤ prefixGraph G σ k := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj] at hab
          rcases hab with ⟨⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
          · by_cases hav : a = v
            · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
              by_cases hip : i = p
              · subst hip; simp at heq; exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq]; exact rfl
              · rw [Function.update_of_ne hip] at heq; exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
            · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
              exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
          · by_cases hbv : b = v
            · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
              by_cases hip : i = p
              · subst hip; simp at heq; exfalso; apply hne_e; rw [(getDesig heG).2.1, ← heq, Sym2.eq_swap]; exact rfl
              · rw [Function.update_of_ne hip] at heq; exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
            · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
              exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
        have he_in_Hk : e ∈ (prefixGraph G σ' k).edgeFinset := by
          rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset]
          exact ⟨hadjG, Or.inl ⟨p, p.isLt, by dsimp only [σ', v, u]; simp⟩⟩
        have hbr : (prefixGraph G σ' k).IsBridge e := by
          rw [(getDesig heG).2.1, SimpleGraph.isBridge_iff]
          intro hr; rw [← (getDesig heG).2.1] at hr; exact hsep (hr.mono hsub)
        have haug_eq : augTwoOut G σ' = augTwoOut G σ := by
          have hH2_eq : prefixGraph G σ' 2 = prefixGraph G σ 2 := by
            ext a b
            simp only [prefixGraph, choiceGraph]
            have hne_i : ∀ (i : Fin k), i.val < 2 → i ≠ p := fun i hi heq => by
              subst heq; omega
            constructor
            · rintro ⟨hG_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · refine ⟨hG_ab, Or.inl ⟨i, hi, ?_⟩⟩
                by_cases hav : a = v
                · subst hav; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hav] using heq
              · refine ⟨hG_ab, Or.inr ⟨i, hi, ?_⟩⟩
                by_cases hbv : b = v
                · subst hbv; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hbv] using heq
            · rintro ⟨hG_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
              · refine ⟨hG_ab, Or.inl ⟨i, hi, ?_⟩⟩
                by_cases hav : a = v
                · subst hav; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hav] using heq
              · refine ⟨hG_ab, Or.inr ⟨i, hi, ?_⟩⟩
                by_cases hbv : b = v
                · subst hbv; simpa [σ', Function.update_of_ne (hne_i i hi)] using heq
                · simpa [σ', Function.update_of_ne hbv] using heq
          have h3_eq : thirdChoice σ' = thirdChoice σ := by
            ext a
            simp only [thirdChoice, show 2 < k by omega, ↓reduceDIte]
            by_cases hav : a = v
            · subst hav
              have hne2 : (⟨2, by omega⟩ : Fin k) ≠ p := fun h => by
                have := congr_arg Fin.val h; simp at this; omega
              simp [σ', Function.update_of_ne hne2]
            · simp [σ', Function.update_of_ne hav]
          unfold augTwoOut; rw [hH2_eq, h3_eq]
        have hnot_aug' : e ∉ (augTwoOut G σ').edgeFinset := by
          rw [haug_eq, SimpleGraph.mem_edgeFinset]
          intro hmem
          have hmem2 : (augTwoOut G σ).Adj v u := by rw [(getDesig heG).2.1] at hmem; exact hmem
          have hle := augTwoOut_le_prefix G hk σ hmem2
          exact hsep (SimpleGraph.Adj.reachable hle)
        simp only [Target, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hσ', ⟨(mem_bridges_iff_11 _ _).2 ⟨he_in_Hk, hbr⟩, hnot_aug'⟩, ?_⟩
        rw [dif_pos heG]; exact hp_cs
    · intro x₁ hx₁ x₂ hx₂ heq
      have hprop : ∀ x ∈ (Fwd1.disjSum Fwd2 : Set _),
          ∃ (σ : V → Fin k → V) (e : Sym2 V) (p : Fin k) (heG : e ∈ G.edgeFinset) (rot : Bool),
            (x = Sum.inl ⟨σ, e⟩ ∧ p = ⟨2, by omega⟩ ∧
              (rot = true ↔ leader w (prefixGraph G σ 2) (getDesig heG).1.1 = (getDesig heG).1.1) ∨
             x = Sum.inr ⟨σ, (e, p)⟩ ∧ 3 ≤ p.val ∧ rot = false) ∧
            σ ∈ outcomes G k ∧
            (∀ q : Fin k, σ (getDesig heG).1.1 q ≠ (getDesig heG).1.2) ∧
            2 ≤ p.val ∧
            (f x).1 (getDesig heG).1.1 p = (getDesig heG).1.2 ∧
            (∀ q : Fin k, 2 ≤ q.val → q ≠ p → (f x).1 (getDesig heG).1.1 q ≠ (getDesig heG).1.2) ∧
            (f x).2.1 = e ∧
            (f x).2.2.1 = (if rot then (1 : Fin 2) else 0) ∧
            (rot = true → σ = Function.update (f x).1 (getDesig heG).1.1 fun i =>
              if i = 0 then (f x).2.2.2 else if i = p then (f x).1 (getDesig heG).1.1 0 else (f x).1 (getDesig heG).1.1 i) ∧
            (rot = false → σ = Function.update (f x).1 (getDesig heG).1.1
              (Function.update ((f x).1 (getDesig heG).1.1) p (f x).2.2.2)) := by
        intro x hx
        rcases x with ⟨σ, e⟩ | ⟨σ, e, p⟩
        · have hx1 : ⟨σ, e⟩ ∈ Fwd1 := by simpa using hx
          have hσ : σ ∈ outcomes G k := (Finset.mem_sigma.1 hx1).1
          have he1 : e ∈ Fwd1Set σ := (Finset.mem_sigma.1 hx1).2
          have hcross : e ∈ crossingEdges G (prefixGraph G σ k) := (Finset.mem_filter.1 he1).1
          have heG : e ∈ G.edgeFinset := (mem_crossingEdges_iff_11 G _ e).1 hcross |>.1
          set v := (getDesig heG).1.1; set u := (getDesig heG).1.2
          have hadjG : G.Adj v u := by
            have h := heG; rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h; exact h
          have hsep : ¬ (prefixGraph G σ k).Reachable v u :=
            (mem_crossingEdges_iff_11 G _ e).1 hcross |>.2 v u (getDesig heG).2.1
          have hno_u : ∀ q : Fin k, σ v q ≠ u := fun q hbad =>
            hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inl ⟨q, q.isLt, hbad⟩⟩)
          let p2 : Fin k := ⟨2, by omega⟩
          by_cases hL2 : leader w (prefixGraph G σ 2) v = v
          · refine ⟨σ, e, p2, heG, true, Or.inl ⟨rfl, rfl, iff_of_true rfl hL2⟩,
              hσ, hno_u, by simp [p2], ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [f]; rw [dif_pos heG, if_pos hL2]; simp [p2]
            · intro q hq2 hqp
              dsimp only [f]; rw [dif_pos heG, if_pos hL2]
              have hq0 : q ≠ 0 := fun h => by subst h; simp at hq2
              dsimp only [p2] at hqp
              simp [Function.update_self, hq0, hqp]; exact hno_u q
            · dsimp only [f]; rw [dif_pos heG, if_pos hL2]
            · dsimp only [f]; rw [dif_pos heG, if_pos hL2]; rfl
            · intro _
              dsimp only [f]; rw [dif_pos heG, if_pos hL2]
              funext a i
              by_cases hav : a = v
              · subst hav; simp only [Function.update_self]
                by_cases hi0 : i = 0
                · subst hi0; dsimp only [v]; simp [Function.update_self]
                · by_cases hip : i = p2
                  · subst hip; dsimp only [v, p2] at *; simp [Function.update_self, hi0]
                  · dsimp only [v, p2] at *; simp [Function.update_self, hi0, hip]
              · dsimp only [v] at hav; simp [hav]
            · intro h; simp at h
          · refine ⟨σ, e, p2, heG, false, Or.inl ⟨rfl, rfl, iff_of_false (by simp) hL2⟩,
              hσ, hno_u, by simp [p2], ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [f]; rw [dif_pos heG, if_neg hL2]; simp [p2]
            · intro q _ hqp
              dsimp only [f]; rw [dif_pos heG, if_neg hL2]
              simp [p2, Function.update_of_ne hqp]; exact hno_u q
            · dsimp only [f]; rw [dif_pos heG, if_neg hL2]
            · dsimp only [f]; rw [dif_pos heG, if_neg hL2]; rfl
            · intro h; simp at h
            · intro _
              dsimp only [f]; rw [dif_pos heG, if_neg hL2]
              funext a i
              by_cases hav : a = v
              · subst hav; simp only [Function.update_self]
                by_cases hip : i = p2
                · subst hip; simp [p2]
                · dsimp only [p2] at hip; simp [hip, p2]
              · dsimp only [v] at hav; simp [hav]
        · have hx2 : ⟨σ, (e, p)⟩ ∈ Fwd2 := by simpa using hx
          have hσ : σ ∈ outcomes G k := (Finset.mem_sigma.1 hx2).1
          have hmem2 := Finset.mem_product.1 (Finset.mem_sigma.1 hx2).2
          have hcross : e ∈ crossingEdges G (prefixGraph G σ k) := hmem2.1
          have hp3 : 3 ≤ p.val := (Finset.mem_filter.1 hmem2.2).2
          have heG : e ∈ G.edgeFinset := (mem_crossingEdges_iff_11 G _ e).1 hcross |>.1
          set v := (getDesig heG).1.1; set u := (getDesig heG).1.2
          have hadjG : G.Adj v u := by
            have h := heG; rw [(getDesig heG).2.1, SimpleGraph.mem_edgeFinset] at h; exact h
          have hsep : ¬ (prefixGraph G σ k).Reachable v u :=
            (mem_crossingEdges_iff_11 G _ e).1 hcross |>.2 v u (getDesig heG).2.1
          have hno_u : ∀ q : Fin k, σ v q ≠ u := fun q hbad =>
            hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inl ⟨q, q.isLt, hbad⟩⟩)
          refine ⟨σ, e, p, heG, false, Or.inr ⟨rfl, hp3, rfl⟩,
            hσ, hno_u, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [f]; rw [dif_pos heG]; simp
          · intro q _ hqp
            dsimp only [f]; rw [dif_pos heG]; simp [Function.update_of_ne hqp]; exact hno_u q
          · dsimp only [f]; rw [dif_pos heG]
          · dsimp only [f]; rw [dif_pos heG]; rfl
          · intro h; simp at h
          · intro _
            dsimp only [f]; rw [dif_pos heG]
            funext a i
            by_cases hav : a = v
            · subst hav; simp only [Function.update_self]
              by_cases hip : i = p
              · subst hip; simp
              · simp [hip]
            · dsimp only [v] at hav; simp [hav]
      obtain ⟨σ₁, e₁, p₁, heG₁, rot₁, hkind₁, _, _, hp1_2, hf1_p, hf1_other, hf1_e, hf1_rot, hf1_t, hf1_f⟩ := hprop x₁ hx₁
      obtain ⟨σ₂, e₂, p₂, heG₂, rot₂, hkind₂, _, _, hp2_2, hf2_p, hf2_other, hf2_e, hf2_rot, hf2_t, hf2_f⟩ := hprop x₂ hx₂
      have he_eq : e₁ = e₂ := by rw [← hf1_e, ← hf2_e, heq]
      subst he_eq
      have hrot_eq : rot₁ = rot₂ := by
        have h : (if rot₁ then (1 : Fin 2) else 0) = (if rot₂ then (1 : Fin 2) else 0) := by
          rw [← hf1_rot, ← hf2_rot, heq]
        cases rot₁ <;> cases rot₂ <;> simp at h <;> try rfl
      subst hrot_eq
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have h1 := hf1_other p₂ hp2_2 (Ne.symm hne)
        rw [heq] at h1
        exact h1 hf2_p
      subst hp_eq
      have hσ_eq : σ₁ = σ₂ := by
        cases rot₁
        · rw [hf1_f rfl, hf2_f rfl, heq]
        · rw [hf1_t rfl, hf2_t rfl, heq]
      subst hσ_eq
      rcases hkind₁ with ⟨rfl, hp1_eq, _⟩ | ⟨rfl, hp1_3, _⟩
      · rcases hkind₂ with ⟨rfl, _, _⟩ | ⟨_, hp2_3, _⟩
        · rfl
        · rw [hp1_eq] at hp2_3; simp at hp2_3
      · rcases hkind₂ with ⟨_, hp2_eq, _⟩ | ⟨rfl, _, _⟩
        · rw [hp2_eq] at hp1_3; simp at hp1_3
        · rfl
  have hnat : (k - 2) * ∑ σ ∈ outcomes G k, crossingCount G (prefixGraph G σ k) ≤
      3 * ∑ σ ∈ outcomes G k, degPotential G (augTwoOut G σ) := by
    have heta_sum : ∑ σ ∈ outcomes G k, (etaSet σ).card ≤
        ∑ σ ∈ outcomes G k, degPotential G (augTwoOut G σ) :=
      Finset.sum_le_sum heta_le
    linarith [hFwd_sum, hFwd_le, hTarget_le, heta_sum]
  have hreal : ((k : ℝ) - 2) * ∑ σ ∈ outcomes G k, (crossingCount G (prefixGraph G σ k) : ℝ) ≤
      3 * ∑ σ ∈ outcomes G k, (degPotential G (augTwoOut G σ) : ℝ) := by
    have h1 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    rw [← h1]
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((outcomes G k).card : ℝ) :=
    Nat.cast_pos.2 (outcomes_nonempty G k).card_pos
  unfold kOutExpect
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
  exact hreal
