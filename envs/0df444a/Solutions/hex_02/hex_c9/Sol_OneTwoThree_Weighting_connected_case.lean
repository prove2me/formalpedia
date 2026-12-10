-- Prove2me | solution 1 for OneTwoThree.Weighting.connected_case
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:47:42.685682+00:00
-- url     : https://prove2.me/submissions/6fd4ace3-c49a-4a2d-b8a1-6e3e710bb269

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_37.hex_af.Thm_OneTwoThree_Weighting_lemma_2
import Theorems.hex_fb.hex_60.Thm_OneTwoThree_Weighting_lemma_10
import Theorems.hex_68.hex_38.Thm_OneTwoThree_Weighting_deg_one_case
import Theorems.hex_21.hex_09.Thm_OneTwoThree_Weighting_pair_deg_two_case
import Theorems.hex_e5.hex_c5.Thm_OneTwoThree_Weighting_even_blue_case
import Theorems.hex_9a.hex_dc.Thm_OneTwoThree_Weighting_odd_blue_case

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortConn

private lemma split_walk_at {W : Type*} {G : SimpleGraph W} {u v : W}
    (q : G.Walk u v) : ∀ i ≤ q.length,
    ∃ (q₁ : G.Walk u (q.getVert i)) (q₂ : G.Walk (q.getVert i) v),
      q₁.length = i ∧ q₂.length = q.length - i := by
  induction q with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons a b c hab q' ih =>
    intro i hi
    cases i with
    | zero => exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.cons hab q', rfl, rfl⟩
    | succ k =>
      obtain ⟨q₁, q₂, h1, h2⟩ := ih k (by simp at hi; omega)
      exact ⟨SimpleGraph.Walk.cons hab q₁, q₂, by simp [h1], by simp [h2]⟩

private lemma exists_shortest_path_avoiding {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.Connected) {A B : Finset W} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = G.dist a b ∧
      ∀ i, 0 < i → i < p.length → p.getVert i ∉ A ∧ p.getVert i ∉ B := by
  classical
  have hAB : (A ×ˢ B).Nonempty := hA.product hB
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image (A ×ˢ B) (fun q : W × W => G.dist q.1 q.2) hAB
  rw [Finset.mem_product] at hab
  obtain ⟨p₀, hp₀_len⟩ := (hG a b).exists_walk_length_eq_dist
  let p : G.Walk a b := p₀.bypass
  have hp_path : p.IsPath := p₀.bypass_isPath
  have hp_len : p.length = G.dist a b := by
    have hle : p.length ≤ p₀.length := p₀.length_bypass_le_length
    have hge : G.dist a b ≤ p.length := SimpleGraph.dist_le p
    omega
  refine ⟨a, hab.1, b, hab.2, p, hp_path, hp_len, ?_⟩
  intro i hi0 hil
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := split_walk_at p i (by omega)
  constructor
  · intro hmemA
    have hdist_le : G.dist (p.getVert i) b ≤ p.length - i := by
      have := SimpleGraph.dist_le q₂; omega
    have hmin_ab : G.dist a b ≤ G.dist (p.getVert i) b :=
      hmin (p.getVert i, b) (Finset.mem_product.mpr ⟨hmemA, hab.2⟩)
    omega
  · intro hmemB
    have hdist_le : G.dist a (p.getVert i) ≤ i := by
      have := SimpleGraph.dist_le q₁; omega
    have hmin_ab : G.dist a b ≤ G.dist a (p.getVert i) :=
      hmin (a, p.getVert i) (Finset.mem_product.mpr ⟨hab.1, hmemB⟩)
    omega

private lemma compl_pair_case {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hconn'' : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx3 : 3 ≤ G.degree x) (hy2 : 2 ≤ G.degree y) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  let V'' : Finset V := ({x, y} : Finset V)ᶜ
  have hV''_coe : (V'' : Set V) = ({x, y}ᶜ : Set V) := by ext v; simp [V'']; tauto
  let G'' : SimpleGraph ↥V'' := G.induce (V'' : Set V)
  have hG''_conn : G''.Connected := by
    have hiso : G.induce ({x, y}ᶜ : Set V) ≃g G'' :=
      { toFun := fun v => ⟨v.1, by rw [← Finset.mem_coe, hV''_coe]; exact v.2⟩
        invFun := fun v => ⟨v.1, by rw [← hV''_coe]; exact v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hiso.connected_iff.mp hconn''
  let A : Finset ↥V'' := univ.filter fun v => G.Adj x v.1
  let B_nbr : Finset ↥V'' := univ.filter fun v => G.Adj y v.1
  have hA : A.Nonempty := by
    have hdiff : (G.neighborFinset x \ {y}).Nonempty := by
      have h1 : #(G.neighborFinset x \ {y}) ≥ #(G.neighborFinset x) - #({y} : Finset V) :=
        Finset.le_card_sdiff _ _
      rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h1
      exact Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hdiff
    rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_singleton] at ha
    have haV'' : a ∈ V'' := by simp [V'', ha.1.ne.symm, ha.2]
    exact ⟨⟨a, haV''⟩, by simp [A, ha.1]⟩
  have hB_nbr : B_nbr.Nonempty := by
    have hdiff : (G.neighborFinset y \ {x}).Nonempty := by
      have h1 : #(G.neighborFinset y \ {x}) ≥ #(G.neighborFinset y) - #({x} : Finset V) :=
        Finset.le_card_sdiff _ _
      rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h1
      exact Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hdiff
    rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_singleton] at hb
    have hbV'' : b ∈ V'' := by simp [V'', hb.1.ne.symm, hb.2]
    exact ⟨⟨b, hbV''⟩, by simp [B_nbr, hb.1]⟩
  obtain ⟨zx, hzxA, zy, hzyB, p'', hp''_path, hp''_dist, hp''_avoid⟩ :=
    exists_shortest_path_avoiding hG''_conn hA hB_nbr
  obtain ⟨R₀, hR₀_ind, hR₀_conn, halt, hzx_notR₀⟩ :=
    OneTwoThree.Weighting.lemma_2 G'' hG''_conn p'' hp''_dist false
  simp only [Bool.false_eq_true, iff_false] at hzx_notR₀
  let R : Finset V := R₀.image Subtype.val
  let B : Finset V := R₀ᶜ.image Subtype.val
  have hdisj : Disjoint R B := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp h2
    have := Subtype.ext heq; subst this
    exact (Finset.mem_compl.mp hu₂) hu₁
  have hunion : R ∪ B = V'' := by
    ext v; simp only [R, B, Finset.mem_union, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact u.2
    · intro hv
      by_cases h : (⟨v, hv⟩ : ↥V'') ∈ R₀
      · exact Or.inl ⟨⟨v, hv⟩, h, rfl⟩
      · exact Or.inr ⟨⟨v, hv⟩, h, rfl⟩
  have hRindep : G.IsIndepSet (R : Set V) := by
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hR₀_ind hu' hv' fun h => huv (congr_arg Subtype.val h)
  have hRB_conn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected := by
    have hiso : G''.between (R₀ : Set ↥V'') (R₀ : Set ↥V'')ᶜ ≃g
        (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) :=
      { toFun := fun u => ⟨u.1, by rw [Finset.mem_coe, hunion]; exact u.2⟩
        invFun := fun u => ⟨u.1, hunion ▸ Finset.mem_coe.mp u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.induce_adj, SimpleGraph.between_adj, Set.mem_compl_iff,
            Finset.mem_coe, R, B, Finset.mem_image, Finset.mem_compl]
          simp [G''] }
    exact hiso.connected_iff.mp hR₀_conn
  have hzxB : zx.1 ∈ G.neighborFinset x ∩ B := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨(Finset.mem_filter.mp hzxA).2, Finset.mem_image.mpr ⟨zx, Finset.mem_compl.mpr hzx_notR₀, rfl⟩⟩
  by_cases hBeven : Even #B
  · exact OneTwoThree.Weighting.even_blue_case G hxy hx3 hy2 R B
      ⟨hdisj, hunion, hRindep, hRB_conn, hBeven⟩ ⟨zx.1, hzxB⟩
  · have hBodd : Odd #B := Nat.not_even_iff_odd.mp hBeven
    have hzy_mem : zy.1 ∈ G.neighborFinset y \ {x} := by
      rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨(Finset.mem_filter.mp hzyB).2, ?_⟩
      have hzyV : zy.1 ∈ V'' := zy.2
      simp only [V'', Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hzyV
      exact hzyV.1
    have hlift : ∀ {u v : ↥V''} (q : G''.Walk u v),
        (∀ i < q.length, (q.getVert i ∈ R₀ ↔ q.getVert (i + 1) ∉ R₀)) →
        ∃ q' : (G.between (R : Set V) (B : Set V)).Walk u.1 v.1,
          q'.length = q.length ∧
          q'.support = q.support.map Subtype.val ∧
          ∀ i ≤ q.length, q'.getVert i = (q.getVert i).1 := by
      intro u v q
      induction q with
      | nil =>
        intro _
        refine ⟨SimpleGraph.Walk.nil, rfl, rfl, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ k => simp at hi
      | @cons a b c hab q' ih =>
        intro halt'
        have hstep : a ∈ R₀ ↔ b ∉ R₀ := by
          have := halt' 0 (by simp); simpa using this
        have hadj_bet : (G.between (R : Set V) (B : Set V)).Adj a.1 b.1 := by
          refine ⟨hab, ?_⟩
          by_cases haR : a ∈ R₀
          · exact Or.inl ⟨Finset.mem_image.mpr ⟨a, haR, rfl⟩,
              Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr (hstep.mp haR), rfl⟩⟩
          · exact Or.inr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr haR, rfl⟩,
              Finset.mem_image.mpr ⟨b, not_not.mp (hstep.not.mp haR), rfl⟩⟩
        have halt_tail : ∀ i < q'.length, (q'.getVert i ∈ R₀ ↔ q'.getVert (i + 1) ∉ R₀) := fun i hi => by
          have := halt' (i + 1) (by simp; omega); simpa using this
        obtain ⟨q'', hlen'', hsupp'', hgv''⟩ := ih halt_tail
        refine ⟨SimpleGraph.Walk.cons hadj_bet q'', by simp [hlen''], by simp [hsupp''], fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ k => simp only [SimpleGraph.Walk.getVert_cons_succ]; exact hgv'' k (by simp at hi; omega)
    obtain ⟨p, hp_len, hp_supp, hp_gv⟩ := hlift p'' halt
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hp_supp]
      exact hp''_path.support_nodup.map Subtype.val_injective
    have hp_avoid : ∀ i, 0 < i → i < p.length → ¬ G.Adj x (p.getVert i) ∧ ¬ G.Adj y (p.getVert i) := by
      intro i hi0 hil
      rw [hp_len] at hil
      rw [hp_gv i (by omega)]
      have hnot := hp''_avoid i hi0 hil
      exact ⟨fun hadj => hnot.1 (by simp [A, hadj]), fun hadj => hnot.2 (by simp [B_nbr, hadj])⟩
    exact OneTwoThree.Weighting.odd_blue_case G hxy R B hdisj hunion hRindep hRB_conn hBodd
      hzxB hzy_mem p hp_path hp_avoid

end OneTwoThreePortConn

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  by_cases hdeg1 : ∃ x : V, G.degree x = 1
  · exact OneTwoThree.Weighting.deg_one_case G hG hV hdeg1
  · have hmin2 : ∀ v : V, 2 ≤ G.degree v := by
      intro v
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hG v w
      have hpos : 0 < G.degree v := by
        cases p with
        | nil => exact absurd rfl hw.symm
        | @cons _ u _ hvu _ =>
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩
      have hne1 : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
      omega
    obtain ⟨x, y, hxy, hconn''⟩ := OneTwoThree.Weighting.lemma_10 G hG hmin2
    by_cases h22 : G.degree x = 2 ∧ G.degree y = 2
    · exact OneTwoThree.Weighting.pair_deg_two_case G hxy hconn'' h22.1 h22.2
    · have hx2 := hmin2 x
      have hy2 := hmin2 y
      by_cases hx3 : 3 ≤ G.degree x
      · exact OneTwoThreePortConn.compl_pair_case G hxy hconn'' hx3 hy2
      · have hy3 : 3 ≤ G.degree y := by omega
        have hconn''_symm : (G.induce ({y, x}ᶜ : Set V)).Connected := by rwa [Set.pair_comm]
        exact OneTwoThreePortConn.compl_pair_case G hxy.symm hconn''_symm hy3 hx2
