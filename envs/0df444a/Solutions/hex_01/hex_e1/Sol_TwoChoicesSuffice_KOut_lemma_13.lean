-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T20:30:57.710489+00:00
-- url     : https://prove2.me/submissions/9dcf7f15-fd21-4767-9d0a-602098923f9c

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Definitions.hex_03.hex_c2.Def_TwoChoicesSuffice_KOut_Coloring
import Definitions.hex_f1.hex_2e.Def_TwoChoicesSuffice_KOut_Marked
import Theorems.hex_a7.hex_a5.Thm_TwoChoicesSuffice_KOut_lemma_14

open scoped Classical

namespace Lemma13Helpers

open TwoChoicesSuffice.KOut

section UnorderedHelpers

variable {V : Type*} [Fintype V]

lemma mem_choiceSet_of_adj_13 (G : SimpleGraph V) {v u : V} (h : G.Adj v u) :
    u ∈ choiceSet G v := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩⟩
  simp [choiceSet, hne, h]

lemma adj_of_mem_choiceSet_of_adj_13 (G : SimpleGraph V) {v w u : V}
    (hu : u ∈ choiceSet G v) (hw : G.Adj v w) : G.Adj v u := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
  unfold choiceSet at hu
  rw [if_pos hne] at hu
  exact (Finset.mem_filter.1 hu).2

lemma mem_outcomes_iff_13 (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k → V) :
    σ ∈ outcomes G k ↔ ∀ v i, σ v i ∈ choiceSet G v := by
  simp [outcomes]

lemma mem_crossingEdges_iff_13 (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ crossingEdges G H ↔
      e ∈ G.edgeFinset ∧ ∀ u v : V, e = s(u, v) → ¬ H.Reachable u v := by
  simp [crossingEdges]

lemma mem_bridges_iff_13 (H : SimpleGraph V) (e : Sym2 V) :
    e ∈ bridges H ↔ e ∈ H.edgeFinset ∧ H.IsBridge e := by
  simp [bridges]

lemma mem_properColorings_iff_13 (q : ℕ) (H : SimpleGraph V) (c : V → Fin q) :
    c ∈ properColorings q H ↔ ∀ u v, H.Adj u v → c u ≠ c v := by
  simp [properColorings]

lemma mem_reserved_iff_13 (σ : V → Fin 2 → V) (S : Finset V) (v : V) :
    v ∈ reserved σ S ↔ v ∈ S ∧ σ v 1 ∉ S := by
  simp [reserved]

lemma ten_mul_card_zero_eq_numColorings (H : SimpleGraph V) (v : V) :
    10 * ((properColorings 10 H).filter fun c => c v = 0).card = numColorings 10 H := by
  let A := (properColorings 10 H).filter fun c => c v = 0
  have hcard : (A ×ˢ (Finset.univ : Finset (Fin 10))).card = (properColorings 10 H).card := by
    refine Finset.card_bij (fun p _ => fun x => p.1 x + p.2) ?_ ?_ ?_
    · rintro ⟨c, a⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, mem_properColorings_iff_13] at hp
      rw [mem_properColorings_iff_13]
      intro x y hxy heq
      exact hp.1.1 x y hxy (add_right_cancel heq)
    · rintro ⟨c₁, a₁⟩ hp₁ ⟨c₂, a₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      have hv1 : c₁ v = 0 := hp₁.1.2
      have hv2 : c₂ v = 0 := hp₂.1.2
      have ha : a₁ = a₂ := by
        have := congr_fun heq v
        simpa [hv1, hv2] using this
      subst ha
      have hc : c₁ = c₂ := by
        funext x
        have h := congr_fun heq x
        dsimp only at h
        exact add_right_cancel h
      subst hc; rfl
    · intro c hc
      refine ⟨(fun x => c x - c v, c v), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, Finset.mem_univ _⟩, ?_⟩
      · rw [mem_properColorings_iff_13] at hc ⊢
        intro x y hxy heq
        exact hc x y hxy (sub_left_inj.1 heq)
      · simp
      · ext x; simp
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard
  exact hcard

lemma path_from_sink_ne_u (G : SimpleGraph V) (σ : V → Fin 2 → V) (u : V) :
    let H' := (prefixGraph G σ 1).deleteEdges {e | u ∈ e}
    ∀ {a b : V} (p : H'.Walk a b), p.IsPath → σ a 0 = u → a ≠ b → σ b 0 ≠ u := by
  intro H' a b p hp ha hne
  have hadj_imp : ∀ {x y : V}, H'.Adj x y → (σ x 0 = y ∨ σ y 0 = x) ∧ x ≠ u ∧ y ≠ u := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hnu⟩
    · have hi0 : i = 0 := by ext; omega
      subst hi0
      refine ⟨Or.inl heq, fun h => hnu (by simp [h]), fun h => hnu (by simp [h])⟩
    · have hi0 : i = 0 := by ext; omega
      subst hi0
      refine ⟨Or.inr heq, fun h => hnu (by simp [h]), fun h => hnu (by simp [h])⟩
  have haux : ∀ {x y : V} (q : H'.Walk x y) (prev : V), q.IsPath → prev ∉ q.support →
      σ x 0 = prev → prev ≠ u → σ y 0 ≠ u := by
    intro x y q
    induction q with
    | nil =>
      intro prev _ _ hx hpu
      rw [hx]; exact hpu
    | @cons x z y hxz q' ih =>
      intro prev hq hnot hx hpu
      have hxz' := hadj_imp hxz
      have hz_ne : z ≠ prev := fun h => hnot (h ▸ List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q'))
      have hzx : σ z 0 = x := by
        rcases hxz'.1 with h1 | h2
        · exact absurd (hx.symm.trans h1) hz_ne.symm
        · exact h2
      have hq' : q'.IsPath := hq.of_cons
      have hx_not : x ∉ q'.support := (List.nodup_cons.1 hq.support_nodup).1
      exact ih x hq' hx_not hzx hxz'.2.1
  cases p with
  | nil => exact absurd rfl hne
  | @cons a z b haz p' =>
    have haz' := hadj_imp haz
    have hza : σ z 0 = a := by
      rcases haz'.1 with h1 | h2
      · exact absurd (ha.symm.trans h1) haz'.2.2.symm
      · exact h2
    have ha_not : a ∉ p'.support := (List.nodup_cons.1 hp.support_nodup).1
    exact haux p' a hp.of_cons ha_not hza haz'.2.1

lemma eight_mul_card_both_zero_le (G : SimpleGraph V) (σ : V → Fin 2 → V) {v u : V} (huv : u ≠ v) :
    8 * ((properColorings 10 (prefixGraph G σ 1)).filter fun c => c v = 0 ∧ c u = 0).card ≤
      ((properColorings 10 (prefixGraph G σ 1)).filter fun c => c v = 0).card := by
  let H1 := prefixGraph G σ 1
  let H' := H1.deleteEdges {e | u ∈ e}
  let Kv : Finset V := Finset.univ.filter fun x => H'.Reachable v x
  let Bv : Finset V := Finset.univ.filter fun y => H1.Adj u y ∧ y ∈ Kv
  have hBv_le : Bv.card ≤ 2 := by
    let Y1 := Bv.filter fun y => σ u 0 = y
    let Y2 := Bv.filter fun y => σ u 0 ≠ y
    have hsub : Bv ⊆ Y1 ∪ Y2 := fun y hy => by
      rw [Finset.mem_union]
      by_cases h : σ u 0 = y
      · exact Or.inl (Finset.mem_filter.2 ⟨hy, h⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hy, h⟩)
    have hY1_le : Y1.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      rw [← (Finset.mem_filter.1 ha).2, ← (Finset.mem_filter.1 hb).2]
    have hY2_le : Y2.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      by_contra hab
      have ha' := Finset.mem_filter.1 (Finset.mem_filter.1 ha).1
      have hb' := Finset.mem_filter.1 (Finset.mem_filter.1 hb).1
      have ha_s : σ a 0 = u := by
        rcases ha'.2.1 with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · have hi0 : i = 0 := by ext; omega
          subst hi0; exact absurd heq (Finset.mem_filter.1 ha).2
        · have hi0 : i = 0 := by ext; omega
          subst hi0; exact heq
      have hb_s : σ b 0 = u := by
        rcases hb'.2.1 with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · have hi0 : i = 0 := by ext; omega
          subst hi0; exact absurd heq (Finset.mem_filter.1 hb).2
        · have hi0 : i = 0 := by ext; omega
          subst hi0; exact heq
      have haK : H'.Reachable v a := (Finset.mem_filter.1 ha'.2.2).2
      have hbK : H'.Reachable v b := (Finset.mem_filter.1 hb'.2.2).2
      obtain ⟨q⟩ := haK.symm.trans hbK
      let p := q.toPath
      exact path_from_sink_ne_u G σ u p.1 p.2 ha_s hab hb_s
    calc Bv.card ≤ (Y1 ∪ Y2).card := Finset.card_le_card hsub
      _ ≤ Y1.card + Y2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hY1_le hY2_le
      _ = 2 := rfl
  let A0 := (properColorings 10 H1).filter fun c => c v = 0
  let A00 := (properColorings 10 H1).filter fun c => c v = 0 ∧ c u = 0
  let Avail (c : V → Fin 10) : Finset (Fin 10) := Finset.univ.filter fun k => ∀ y ∈ Bv, c y ≠ k
  have hAvail_ge : ∀ c, 8 ≤ (Avail c).card := by
    intro c
    have hcomp : (Finset.univ \ Bv.image c).card ≤ (Avail c).card := by
      apply Finset.card_le_card
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_image] at hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun y hy hcy => hk.2 ⟨y, hy, hcy⟩⟩
    have hdiff : 8 ≤ (Finset.univ \ Bv.image c).card := by
      have hle : (Bv.image c).card ≤ 2 := Finset.card_image_le.trans hBv_le
      have huniv : (Finset.univ : Finset (Fin 10)).card = 10 := Fintype.card_fin 10
      have hcard_sdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 10)) (Bv.image c)
      have hinter : (Finset.univ ∩ Bv.image c).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hle
      omega
    exact hdiff.trans hcomp
  let P := A00.sigma Avail
  have hP_ge : 8 * A00.card ≤ P.card := by
    rw [Finset.card_sigma]
    calc 8 * A00.card = ∑ _c ∈ A00, 8 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ A00, (Avail c).card := Finset.sum_le_sum (fun c _ => hAvail_ge c)
  have hv_in_Kv : v ∈ Kv := Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩
  let flip (c : V → Fin 10) (k : Fin 10) (x : V) : Fin 10 :=
    if x = u then k else if x ∈ Kv then c x else Equiv.swap 0 k (c x)
  have hP_le : P.card ≤ A0.card := by
    refine Finset.card_le_card_of_injOn (fun p => flip p.1 p.2) ?_ ?_
    · rintro ⟨c, k⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_properColorings_iff_13] at hp
      rcases hp with ⟨⟨hc_prop, hcv, hcu⟩, hk_avail⟩
      have hk_avail' := (Finset.mem_filter.1 hk_avail).2
      rw [Finset.mem_coe, Finset.mem_filter, mem_properColorings_iff_13]
      refine ⟨fun a b hab => ?_, ?_⟩
      · have hne_ab : c a ≠ c b := hc_prop a b hab
        by_cases hau : a = u
        · subst hau
          have hbu : b ≠ a := (H1.ne_of_adj hab).symm
          simp only [flip, ↓reduceIte, hbu]
          by_cases hbK : b ∈ Kv
          · simp only [hbK, ↓reduceIte]
            exact (hk_avail' b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hbK⟩)).symm
          · simp only [hbK, ↓reduceIte]
            intro h
            have hcb : c b = 0 := by
              rw [← Equiv.swap_apply_left 0 k] at h
              exact Equiv.injective _ h.symm
            exact hne_ab (hcu.trans hcb.symm)
        · by_cases hbu : b = u
          · subst hbu
            simp only [flip, hau, ↓reduceIte]
            by_cases haK : a ∈ Kv
            · simp only [haK, ↓reduceIte]
              exact hk_avail' a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab.symm, haK⟩)
            · simp only [haK, ↓reduceIte]
              intro h
              have hca : c a = 0 := by
                rw [← Equiv.swap_apply_left 0 k] at h
                exact Equiv.injective _ h
              exact hne_ab (hca.trans hcu.symm)
          · simp only [flip, hau, hbu, ↓reduceIte]
            have hK_iff : a ∈ Kv ↔ b ∈ Kv := by
              have h_edge : H'.Adj a b := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hab, fun hmem => ?_⟩
                rcases Sym2.mem_iff.1 hmem with rfl | rfl <;> contradiction
              simp only [Kv, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ha => ha.trans (SimpleGraph.Adj.reachable h_edge),
                     fun hb => hb.trans (SimpleGraph.Adj.reachable h_edge.symm)⟩
            by_cases haK : a ∈ Kv
            · have hbK : b ∈ Kv := hK_iff.1 haK
              simp only [haK, hbK, ↓reduceIte]
              exact hne_ab
            · have hbK : b ∉ Kv := fun h => haK (hK_iff.2 h)
              simp only [haK, hbK, ↓reduceIte]
              exact (Equiv.injective _).ne hne_ab
      · dsimp only at hcv; simp only [flip, if_neg huv.symm, if_pos hv_in_Kv, hcv]
    · rintro ⟨c₁, k₁⟩ hp₁ ⟨c₂, k₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hcu₁ : c₁ u = 0 := hp₁.1.2.2
      have hcu₂ : c₂ u = 0 := hp₂.1.2.2
      have hk : k₁ = k₂ := by
        have := congr_fun heq u
        simpa [flip] using this
      subst hk
      have hc : c₁ = c₂ := by
        funext x
        by_cases hxu : x = u
        · subst hxu; exact hcu₁.trans hcu₂.symm
        · have := congr_fun heq x
          dsimp only [flip] at this
          rw [if_neg hxu, if_neg hxu] at this
          by_cases hxK : x ∈ Kv
          · simpa [hxK] using this
          · simp only [hxK, ↓reduceIte] at this
            exact Equiv.injective _ this
      subst hc; rfl
  exact hP_ge.trans hP_le

lemma eligible_prob_ge (G : SimpleGraph V) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2)
    {v u : V} (hadj : G.Adj v u) :
    (3 / 40 : ℝ) * (numColorings 10 (prefixGraph G σ 1) : ℝ) ≤
      (((properColorings 10 (prefixGraph G σ 1)).filter fun c =>
        v ∈ reserved σ (zeroSet c) ∧ u ∉ zeroSet c).card : ℝ) := by
  let H1 := prefixGraph G σ 1
  let A := (properColorings 10 H1).filter fun c => c v = 0
  have huv : u ≠ v := (G.ne_of_adj hadj).symm
  have hw_adj : G.Adj v (σ v 1) :=
    adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ v 1) hadj
  have hwv : σ v 1 ≠ v := (G.ne_of_adj hw_adj).symm
  have h10 : 10 * (A.card : ℝ) = (numColorings 10 H1 : ℝ) := by
    exact_mod_cast ten_mul_card_zero_eq_numColorings H1 v
  have hu_le : 8 * ((A.filter fun c => c u = 0).card : ℝ) ≤ (A.card : ℝ) := by
    have h := eight_mul_card_both_zero_le G σ huv
    have heq : (properColorings 10 H1).filter (fun c => c v = 0 ∧ c u = 0) =
        A.filter (fun c => c u = 0) := by
      ext c; simp only [A, Finset.mem_filter]; tauto
    rw [heq] at h
    exact_mod_cast h
  have hw_le : 8 * ((A.filter fun c => c (σ v 1) = 0).card : ℝ) ≤ (A.card : ℝ) := by
    have h := eight_mul_card_both_zero_le G σ hwv
    have heq : (properColorings 10 H1).filter (fun c => c v = 0 ∧ c (σ v 1) = 0) =
        A.filter (fun c => c (σ v 1) = 0) := by
      ext c; simp only [A, Finset.mem_filter]; tauto
    rw [heq] at h
    exact_mod_cast h
  have hsub : A ⊆ ((properColorings 10 H1).filter fun c => v ∈ reserved σ (zeroSet c) ∧ u ∉ zeroSet c) ∪
      (A.filter fun c => c u = 0) ∪ (A.filter fun c => c (σ v 1) = 0) := by
    intro c hc
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hcu : c u = 0
    · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hc, hcu⟩))
    · by_cases hcw : c (σ v 1) = 0
      · exact Or.inr (Finset.mem_filter.2 ⟨hc, hcw⟩)
      · left; left
        have hc' := Finset.mem_filter.1 hc
        rw [Finset.mem_filter, mem_reserved_iff_13]
        refine ⟨hc'.1, ⟨?_, ?_⟩, ?_⟩ <;> simp [zeroSet, hc'.2, hcu, hcw]
  have hcard_le : A.card ≤ ((properColorings 10 H1).filter fun c =>
        v ∈ reserved σ (zeroSet c) ∧ u ∉ zeroSet c).card +
      (A.filter fun c => c u = 0).card + (A.filter fun c => c (σ v 1) = 0).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcard_real : (A.card : ℝ) ≤ (((properColorings 10 H1).filter fun c =>
        v ∈ reserved σ (zeroSet c) ∧ u ∉ zeroSet c).card : ℝ) +
      ((A.filter fun c => c u = 0).card : ℝ) + ((A.filter fun c => c (σ v 1) = 0).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

lemma numColorings_restrict_eq (G : SimpleGraph V) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2) :
    let V' : Set V := {x : V | ∃ y, G.Adj x y}
    let G' : SimpleGraph V' := G.induce V'
    let σ' : V' → Fin 2 → V' := fun x i =>
      ⟨σ x.1 i, by
        obtain ⟨y, hy⟩ := x.2
        have hadj := adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ x.1 i) hy
        exact ⟨x.1, hadj.symm⟩⟩
    (numColorings 10 (prefixGraph G σ 1) : ℝ) =
      (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
        (numColorings 10 (prefixGraph G' σ' 1) : ℝ) := by
  intro V' G' σ'
  let Iso := {x : V // ¬ ∃ y, G.Adj x y}
  have hcard : (properColorings 10 (prefixGraph G σ 1)).card =
      ((properColorings 10 (prefixGraph G' σ' 1)) ×ˢ (Finset.univ : Finset (Iso → Fin 10))).card := by
    refine Finset.card_bij (fun c _ => (fun x => c x.1, fun x => c x.1)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_product, mem_properColorings_iff_13]
      refine ⟨?_, Finset.mem_univ _⟩
      intro a b hab
      apply (mem_properColorings_iff_13 10 (prefixGraph G σ 1) c).1 hc a.1 b.1
      rcases hab with ⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
      · exact ⟨hadjG, Or.inl ⟨i, hi, congr_arg Subtype.val heq⟩⟩
      · exact ⟨hadjG, Or.inr ⟨i, hi, congr_arg Subtype.val heq⟩⟩
    · intro c₁ _ c₂ _ heq
      funext x
      by_cases hx : ∃ y, G.Adj x y
      · have h := congr_fun (Prod.mk.inj heq).1 ⟨x, hx⟩; exact h
      · have h := congr_fun (Prod.mk.inj heq).2 ⟨x, hx⟩; exact h
    · rintro ⟨c', d⟩ hmem
      rw [Finset.mem_product] at hmem
      let c : V → Fin 10 := fun x => if hx : ∃ y, G.Adj x y then c' ⟨x, hx⟩ else d ⟨x, hx⟩
      refine ⟨c, ?_, ?_⟩
      · rw [mem_properColorings_iff_13]
        intro a b hab
        have hadjG : G.Adj a b := hab.1
        have ha : ∃ y, G.Adj a y := ⟨b, hadjG⟩
        have hb : ∃ y, G.Adj b y := ⟨a, hadjG.symm⟩
        simp only [c, dif_pos ha, dif_pos hb]
        apply (mem_properColorings_iff_13 10 (prefixGraph G' σ' 1) c').1 hmem.1 ⟨a, ha⟩ ⟨b, hb⟩
        rcases hab with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · exact ⟨hadjG, Or.inl ⟨i, hi, Subtype.ext heq⟩⟩
        · exact ⟨hadjG, Or.inr ⟨i, hi, Subtype.ext heq⟩⟩
      · exact Prod.ext (funext fun x => by dsimp only [c]; rw [dif_pos (show ∃ y, G.Adj x.1 y from x.2)])
          (funext fun x => by dsimp only [c]; rw [dif_neg x.2])
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  unfold numColorings
  rw [hcard]
  push_cast
  ring

lemma mem_directedCycles_iff_13 {W : Type*} [Fintype W] (f : W → W) (Q : Finset W) :
    Q ∈ directedCycles f ↔ ∃ a ∈ Function.periodicPts f, cycleOf f a = Q := by
  simp [directedCycles]

lemma mem_cycleOf_iff_13 {W : Type*} [Fintype W] (f : W → W) (a z : W) :
    z ∈ cycleOf f a ↔ ∃ m ∈ Finset.range (Function.minimalPeriod f a), f^[m] a = z := by
  simp [cycleOf]

lemma prod_sdiff_directedCycles_13 {W : Type*} [Fintype W] (f f' : W → W)
    (hsub : directedCycles f' ⊆ directedCycles f) (g : Finset W → ℝ) :
    ∏ Q ∈ directedCycles f, g Q =
      (∏ Q ∈ directedCycles f', g Q) * (∏ Q ∈ directedCycles f \ directedCycles f', g Q) := by
  rw [← Finset.prod_sdiff hsub, mul_comm]

lemma cycles_ratio_le (G : SimpleGraph V) (σ σ' : V → Fin 2 → V)
    (hσ : σ ∈ outcomes G 2) (hσ' : σ' ∈ outcomes G 2) (v : V) (hv_mem : ∃ y, G.Adj v y)
    (hupd : ∀ x, x ≠ v → σ' x 0 = σ x 0)
    (hsep_H1 : ¬ (prefixGraph G σ 1).Reachable v (σ v 1))
    (hσ'_v0 : σ' v 0 = σ v 1) :
    (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ ≤
      (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by
  let V' : Set V := {x : V | ∃ y, G.Adj x y}
  let G' : SimpleGraph V' := G.induce V'
  have hG' : ∀ x : V', ∃ y : V', G'.Adj x y := fun ⟨x, y, hy⟩ => ⟨⟨y, x, hy.symm⟩, hy⟩
  let σr : V' → Fin 2 → V' := fun x i =>
    ⟨σ x.1 i, by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨x.1, (adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ x.1 i) hy).symm⟩⟩
  let σr' : V' → Fin 2 → V' := fun x i =>
    ⟨σ' x.1 i, by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨x.1, (adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ').1 hσ' x.1 i) hy).symm⟩⟩
  have hσr : σr ∈ outcomes G' 2 := by
    rw [mem_outcomes_iff_13]
    intro x i
    apply mem_choiceSet_of_adj_13 G'
    obtain ⟨y, hy⟩ := x.2
    exact adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ x.1 i) hy
  have hσr' : σr' ∈ outcomes G' 2 := by
    rw [mem_outcomes_iff_13]
    intro x i
    apply mem_choiceSet_of_adj_13 G'
    obtain ⟨y, hy⟩ := x.2
    exact adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ').1 hσ' x.1 i) hy
  have hL1 := lemma_14 G' hG' σr hσr 10 (by omega)
  have hL1' := lemma_14 G' hG' σr' hσr' 10 (by omega)
  have hR1 := numColorings_restrict_eq G σ hσ
  have hR1' := numColorings_restrict_eq G σ' hσ'
  let f : V' → V' := fun x => σr x 0
  let f' : V' → V' := fun x => σr' x 0
  let vr : V' := ⟨v, hv_mem⟩
  have hvr_not_per : vr ∉ Function.periodicPts f' := by
    intro hper
    obtain ⟨p, hp_pos, hp_eq⟩ := hper
    have hiter : ∀ m : ℕ, (f'^[m] (f' vr)).1 = v →
        (prefixGraph G σ 1).Reachable (σ v 1) v := by
      intro m hm
      have hgen : ∀ k (x : V'), (∀ j < k, (f'^[j] x).1 ≠ v) →
          (prefixGraph G σ 1).Reachable x.1 (f'^[k] x).1 := by
        intro k
        induction k with
        | zero => intro x _; exact SimpleGraph.Reachable.refl _
        | @succ k ih =>
          intro x hne
          have hx_ne : x.1 ≠ v := hne 0 (Nat.zero_lt_succ k)
          have hstep : f' x = σr x 0 := Subtype.ext (hupd x.1 hx_ne)
          have hadj1 : (prefixGraph G σ 1).Adj x.1 (f' x).1 := by
            rw [hstep]
            obtain ⟨y, hy⟩ := x.2
            have hadjG := adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ x.1 0) hy
            exact ⟨hadjG, Or.inl ⟨0, by simp, rfl⟩⟩
          have hrest := ih (f' x) (fun j hj => by
            rw [← Function.iterate_succ_apply]
            exact hne (j + 1) (Nat.succ_lt_succ hj))
          rw [Function.iterate_succ_apply]
          exact (SimpleGraph.Adj.reachable hadj1).trans hrest
      have hex : ∃ m₀ ≤ m, (f'^[m₀] (f' vr)).1 = v := ⟨m, le_rfl, hm⟩
      let m₀ := Nat.find hex
      have hm₀_spec := Nat.find_spec hex
      have hne_lt : ∀ j < m₀, (f'^[j] (f' vr)).1 ≠ v := fun j hj heqj =>
        Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hm₀_spec.1, heqj⟩
      have hr := hgen m₀ (f' vr) hne_lt
      have hf'vr : (f' vr).1 = σ v 1 := hσ'_v0
      rw [hf'vr, hm₀_spec.2] at hr
      exact hr
    have hfp : f'^[p - 1] (f' vr) = vr := by
      rw [← Function.iterate_succ_apply f' (p - 1) vr, show (p - 1).succ = p by omega]
      exact hp_eq
    exact hsep_H1 (SimpleGraph.Reachable.symm (hiter (p - 1) (congr_arg Subtype.val hfp)))
  have hsub_cyc : directedCycles f' ⊆ directedCycles f := by
    intro Q hQ
    rw [mem_directedCycles_iff_13] at hQ ⊢
    obtain ⟨a, ha_per, rfl⟩ := hQ
    have hvr_notin : vr ∉ cycleOf f' a := by
      intro hmem
      rw [mem_cycleOf_iff_13] at hmem
      obtain ⟨m, _, hm⟩ := hmem
      apply hvr_not_per
      rw [← hm]
      obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
      refine ⟨p, hp_pos, ?_⟩
      change f'^[p] (f'^[m] a) = f'^[m] a
      rw [← Function.iterate_add_apply f' p m a, Nat.add_comm p m, Function.iterate_add_apply f' m p a, hp_eq]
    have hagree : ∀ m : ℕ, f'^[m] a = f^[m] a := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hm_in : f'^[m] a ∈ cycleOf f' a := by
          rw [mem_cycleOf_iff_13]
          exact ⟨m % Function.minimalPeriod f' a, Finset.mem_range.2 (Nat.mod_lt _
            (Function.minimalPeriod_pos_of_mem_periodicPts ha_per)),
            Function.iterate_mod_minimalPeriod_eq (f := f') (x := a)⟩
        have hne : (f'^[m] a) ≠ vr := fun h => hvr_notin (h ▸ hm_in)
        have hne_val : (f^[m] a).1 ≠ v := by rw [← ih]; exact fun h => hne (Subtype.ext h)
        exact Subtype.ext (hupd _ hne_val)
    have ha_per_f : a ∈ Function.periodicPts f := by
      obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
      exact ⟨p, hp_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, hagree p] using hp_eq⟩
    refine ⟨a, ha_per_f, ?_⟩
    have hper_eq : Function.minimalPeriod f a = Function.minimalPeriod f' a := by
      unfold Function.minimalPeriod
      rw [dif_pos ha_per_f, dif_pos ha_per]
      congr 1; funext p
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hagree]
    unfold cycleOf
    rw [hper_eq]
    congr 1; funext m; exact (hagree m).symm
  let factor (Q : Finset V') : ℝ := 1 + (-1 : ℝ) ^ Q.card / ((10 : ℝ) - 1) ^ (Q.card - 1)
  have hfac_ge : ∀ Q ∈ directedCycles f, (80 / 81 : ℝ) ≤ factor Q := by
    intro Q hQ
    rw [mem_directedCycles_iff_13] at hQ
    obtain ⟨a, ha_per, rfl⟩ := hQ
    have h2 : 2 ≤ (cycleOf f a).card := by
      have ha_in : a ∈ cycleOf f a := by
        rw [mem_cycleOf_iff_13]
        exact ⟨0, Finset.mem_range.2 (Function.minimalPeriod_pos_of_mem_periodicPts ha_per), rfl⟩
      have hne : f a ≠ a := by
        intro h
        have hfa := congr_arg Subtype.val h
        obtain ⟨y, hy⟩ := a.2
        have hadj := adj_of_mem_choiceSet_of_adj_13 G ((mem_outcomes_iff_13 G 2 σ).1 hσ a.1 0) hy
        exact G.ne_of_adj hadj hfa.symm
      have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ha_per
      have hmp_gt : 1 < Function.minimalPeriod f a := by
        by_contra hle
        have h1 : Function.minimalPeriod f a = 1 := by omega
        have hf1 : f^[1] a = a := h1 ▸ Function.iterate_minimalPeriod (f := f) (x := a)
        exact hne (by simpa using hf1)
      have hfa_in : f a ∈ cycleOf f a := by
        rw [mem_cycleOf_iff_13]
        exact ⟨1, Finset.mem_range.2 hmp_gt, rfl⟩
      exact Finset.one_lt_card.2 ⟨a, ha_in, f a, hfa_in, hne.symm⟩
    dsimp only [factor]
    norm_num
    rcases Nat.even_or_odd (cycleOf f a).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (-1 : ℝ) ^ (cycleOf f a).card = 1 := by rw [hk, ← two_mul]; simp [pow_mul]
      rw [this]
      have hpos : (0 : ℝ) ≤ 1 / (9 : ℝ) ^ ((cycleOf f a).card - 1) := by positivity
      linarith
    · have : (-1 : ℝ) ^ (cycleOf f a).card = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      rw [this]
      have h3 : 3 ≤ (cycleOf f a).card := by omega
      have hpow : (9 : ℝ) ^ 2 ≤ (9 : ℝ) ^ ((cycleOf f a).card - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : (1 : ℝ) / (9 : ℝ) ^ ((cycleOf f a).card - 1) ≤ 1 / 81 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        exact_mod_cast hpow
      rw [neg_div]
      linarith
  have hdiff_le_one : (directedCycles f \ directedCycles f').card ≤ 1 := by
    rw [Finset.card_le_one]
    intro Q₁ hQ₁ Q₂ hQ₂
    have hv_in : ∀ Q ∈ directedCycles f \ directedCycles f', vr ∈ Q := by
      intro Q hQ
      rw [Finset.mem_sdiff] at hQ
      by_contra hnot
      apply hQ.2
      rw [mem_directedCycles_iff_13] at hQ ⊢
      obtain ⟨a, ha_per, rfl⟩ := hQ.1
      have hagree : ∀ m : ℕ, f'^[m] a = f^[m] a := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hm_in : f^[m] a ∈ cycleOf f a := by
            rw [mem_cycleOf_iff_13]
            exact ⟨m % Function.minimalPeriod f a, Finset.mem_range.2 (Nat.mod_lt _
              (Function.minimalPeriod_pos_of_mem_periodicPts ha_per)),
              Function.iterate_mod_minimalPeriod_eq (f := f) (x := a)⟩
          have hne_val : (f^[m] a).1 ≠ v := fun h => hnot (by
            have hsub : f^[m] a = vr := Subtype.ext h
            rw [← hsub]; exact hm_in)
          exact Subtype.ext (hupd _ hne_val)
      have ha_per' : a ∈ Function.periodicPts f' := by
        obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
        exact ⟨p, hp_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, hagree p] using hp_eq⟩
      refine ⟨a, ha_per', ?_⟩
      have hper_eq : Function.minimalPeriod f' a = Function.minimalPeriod f a := by
        unfold Function.minimalPeriod
        rw [dif_pos ha_per', dif_pos ha_per]
        congr 1; funext p
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, hagree]
      unfold cycleOf; rw [hper_eq]; congr 1; funext m; exact hagree m
    have hv1 := hv_in Q₁ hQ₁
    have hv2 := hv_in Q₂ hQ₂
    have hcyc_eq : ∀ a₁ ∈ Function.periodicPts f, ∀ a₂ ∈ Function.periodicPts f,
        vr ∈ cycleOf f a₁ → vr ∈ cycleOf f a₂ → cycleOf f a₁ = cycleOf f a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv1 hv2
      rw [mem_cycleOf_iff_13] at hv1 hv2
      obtain ⟨m₁, _, hm₁⟩ := hv1
      obtain ⟨m₂, _, hm₂⟩ := hv2
      have hsub_c : ∀ {b₁ b₂ : V'} {k₁ k₂ : ℕ},
          b₁ ∈ Function.periodicPts f → b₂ ∈ Function.periodicPts f →
          f^[k₁] b₁ = vr → f^[k₂] b₂ = vr → cycleOf f b₁ ⊆ cycleOf f b₂ := by
        intro b₁ b₂ k₁ k₂ hb₁ hb₂ hkb1 hkb2 z hz
        rw [mem_cycleOf_iff_13] at hz ⊢
        obtain ⟨k, _, hk⟩ := hz
        have hp1 := Function.minimalPeriod_pos_of_mem_periodicPts hb₁
        have hp2 := Function.minimalPeriod_pos_of_mem_periodicPts hb₂
        have hper1 : Function.IsPeriodicPt f (Function.minimalPeriod f b₁) b₁ :=
          Function.isPeriodicPt_minimalPeriod f b₁
        have hper2 : Function.IsPeriodicPt f (Function.minimalPeriod f b₂) b₂ :=
          Function.isPeriodicPt_minimalPeriod f b₂
        let p₁ := Function.minimalPeriod f b₁
        let p₂ := Function.minimalPeriod f b₂
        let d := k + k₁ * p₁ - k₁
        have hp_mul : ∀ n : ℕ, f^[n * p₁] b₁ = b₁ := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.succ_mul, Function.iterate_add_apply, hper1.eq, ih]
        have hd_eq : f^[k + k₁ * p₁] b₁ = f^[k] b₁ := by
          rw [Function.iterate_add_apply, hp_mul k₁]
        have hdm : d + k₁ = k + k₁ * p₁ := Nat.sub_add_cancel (by
          calc k₁ = k₁ * 1 := (mul_one k₁).symm
            _ ≤ k₁ * p₁ := Nat.mul_le_mul_left k₁ hp1
            _ ≤ k + k₁ * p₁ := Nat.le_add_left _ _)
        have hz_vr : f^[d] vr = z := by
          rw [← hkb1, ← Function.iterate_add_apply, hdm, hd_eq, hk]
        have hz_b2 : f^[d + k₂] b₂ = z := by
          rw [Function.iterate_add_apply, hkb2, hz_vr]
        refine ⟨(d + k₂) % p₂, Finset.mem_range.2 (Nat.mod_lt (d + k₂) hp2), ?_⟩
        rw [Function.iterate_mod_minimalPeriod_eq, hz_b2]
      exact Finset.Subset.antisymm (hsub_c ha₁ ha₂ hm₁ hm₂) (hsub_c ha₂ ha₁ hm₂ hm₁)
    rw [Finset.mem_sdiff] at hQ₁ hQ₂
    obtain ⟨a₁, ha₁, rfl⟩ := (mem_directedCycles_iff_13 f Q₁).1 hQ₁.1
    obtain ⟨a₂, ha₂, rfl⟩ := (mem_directedCycles_iff_13 f Q₂).1 hQ₂.1
    exact hcyc_eq a₁ ha₁ a₂ ha₂ hv1 hv2
  have hprod_le : (80 / 81 : ℝ) * (∏ Q ∈ directedCycles f', factor Q) ≤
      ∏ Q ∈ directedCycles f, factor Q := by
    rw [prod_sdiff_directedCycles_13 f f' hsub_cyc factor]
    have hdiff_ge : (80 / 81 : ℝ) ≤ ∏ Q ∈ directedCycles f \ directedCycles f', factor Q := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdiff_le_one with h0 | h1
      · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty]; norm_num
      · obtain ⟨Q₀, hQ₀⟩ := Finset.card_eq_one.1 h1
        rw [hQ₀, Finset.prod_singleton]
        exact hfac_ge Q₀ (Finset.mem_sdiff.1 (hQ₀ ▸ Finset.mem_singleton_self Q₀)).1
    have hprod'_nn : 0 ≤ ∏ Q ∈ directedCycles f', factor Q := by
      apply Finset.prod_nonneg
      intro Q hQ
      exact le_trans (by norm_num) (hfac_ge Q (hsub_cyc hQ))
    rw [mul_comm (∏ Q ∈ directedCycles f', factor Q)]
    refine mul_le_mul_of_nonneg_right ?_ hprod'_nn
    convert hdiff_ge; rfl
  have hnum'_pos : (0 : ℝ) < (numColorings 10 (prefixGraph G σ' 1) : ℝ) := by
    unfold numColorings
    exact Nat.cast_pos.2 (Finset.Nonempty.card_pos (properColorings_prefixOne_nonempty G σ'))
  have hratio : (80 / 81 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ) ≤
      (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    rw [hR1, hR1', hL1, hL1']
    have hK_nn : 0 ≤ (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V' := by
      positivity
    calc (80 / 81 : ℝ) * ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
            (((10 : ℝ) - 1) ^ Fintype.card V' * ∏ Q ∈ directedCycles f', factor Q))
        = ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V') *
            ((80 / 81 : ℝ) * ∏ Q ∈ directedCycles f', factor Q) := by ring
      _ ≤ ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V') *
            ∏ Q ∈ directedCycles f, factor Q := mul_le_mul_of_nonneg_left hprod_le hK_nn
      _ = (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
            (((10 : ℝ) - 1) ^ Fintype.card V' * ∏ Q ∈ directedCycles f, factor Q) := by ring
  calc (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹
      ≤ ((80 / 81 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hratio
    _ = (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by ring

end UnorderedHelpers

section OrderedHelpers

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma reachable_leader_13 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  let s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  unfold leader
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

lemma leader_congr_13 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      Finset.univ.filter fun x => H.Reachable v x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  congr 1
  simp_rw [hset]

lemma rankKey_le_leader_13 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  let s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
      have := congr_arg (fun x => (ofLex x).2) haeq
      simpa [rankKey] using this.symm
    rw [← hrank]
    exact haeq.symm
  rw [leader, htop]
  exact hle

lemma leader_idem_13 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    leader w H (leader w H v) = leader w H v :=
  (leader_congr_13 w H (reachable_leader_13 w H v)).symm

lemma leader_eq_of_le_13 (w : V → ℕ) {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {v : V}
    (hv : leader w H₂ v = v) : leader w H₁ v = v := by
  have hr1 : H₁.Reachable v (leader w H₁ v) := reachable_leader_13 w H₁ v
  have hr2 : H₂.Reachable v (leader w H₁ v) := hr1.mono hle
  have hk := rankKey_le_leader_13 w H₂ hr2
  rw [hv] at hk
  have hge : rankKey w v ≤ rankKey w (leader w H₁ v) :=
    rankKey_le_leader_13 w H₁ (SimpleGraph.Reachable.refl v)
  have heq := le_antisymm hk hge
  have := congr_arg (fun x => (ofLex x).2) heq
  simpa [rankKey] using this

lemma not_leader_aug_13 (G H : SimpleGraph V) (t : V → V) (w : V → ℕ)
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
    · exact le_of_lt (lt_of_le_of_lt (rankKey_le_leader_13 w H (SimpleGraph.Reachable.refl a)) h.2)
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
      rwa [leader_congr_13 w H (SimpleGraph.Adj.reachable hH).symm]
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
        have hstep_u : step u = leader w H (t u) := by dsimp only [step]; rw [if_pos ⟨hadj, hcl⟩]
        rw [hy, ← hstep_u, ← Function.iterate_succ_apply step (k - 1) u,
          show (k - 1).succ = k by omega]
        rwa [← huL, ← hx]
      · refine ⟨k + 1, ?_⟩
        have hlead_y : leader w H y = u := by rw [hy, huL]
        have hstep_u : step u = leader w H (t u) := by dsimp only [step]; rw [if_pos ⟨hadj, hcl⟩]
        rw [hlead_y, Function.iterate_succ_apply, hstep_u, ← hx]
        exact hk
  have hreach_T : ∀ {z : V}, J.Reachable v z → z ∈ T := by
    intro z hz
    obtain ⟨q⟩ := hz
    have hgen : ∀ {a b : V} (q : J.Walk a b), a ∈ T → b ∈ T := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih (hT_closed ha hxy)
    exact hgen q hvT
  have hle_v : ∀ {z : V}, J.Reachable v z → rankKey w z ≤ rankKey w v := by
    intro z hz
    obtain ⟨k, hk⟩ := hreach_T hz
    have h1 := rankKey_le_leader_13 w H (SimpleGraph.Reachable.refl z)
    have h2 := hstep_iter_le k (leader w H z)
    rw [hk] at h2
    exact le_trans h1 h2
  have hr := reachable_leader_13 w J v
  have h1 := hle_v hr
  have h2 := rankKey_le_leader_13 w J (SimpleGraph.Reachable.refl v)
  have heq := le_antisymm h1 h2
  have := congr_arg (fun x => (ofLex x).2) heq
  simpa [rankKey] using this

lemma rotation_ratio_le (G : SimpleGraph V) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2)
    (c : V → Fin 10) (v u : V) (hadj_vu : G.Adj v u)
    (hvR : v ∈ reserved σ (zeroSet c))
    (hvB : leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v)
    (hvBplus : leader (relDeg G σ (zeroSet c)) (augBase G σ (zeroSet c)) v ≠ v) :
    let σ' := Function.update σ v (fun i => if i = 0 then σ v 1 else u)
    (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ ≤
      (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by
  intro σ'
  have hσ' : σ' ∈ outcomes G 2 := by
    rw [mem_outcomes_iff_13] at hσ ⊢
    intro a i
    by_cases hav : a = v
    · subst hav; dsimp only [σ']; rw [Function.update_self]
      split_ifs
      · exact hσ a 1
      · exact mem_choiceSet_of_adj_13 G hadj_vu
    · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
  have haug_prop := not_leader_aug_13 G (baseGraph G σ (zeroSet c)) (reservedChoice σ (zeroSet c))
    (relDeg G σ (zeroSet c)) hvB hvBplus
  have hrc : reservedChoice σ (zeroSet c) v = σ v 1 := by simp [reservedChoice, hvR]
  rw [hrc] at haug_prop
  have hsep_B : ¬ (baseGraph G σ (zeroSet c)).Reachable v (σ v 1) := by
    intro hr
    have hcl := haug_prop.2
    unfold CompLower at hcl
    rw [leader_congr_13 _ _ hr] at hcl
    exact lt_irrefl _ hcl
  have hsep_H1 : ¬ (prefixGraph G σ 1).Reachable v (σ v 1) := by
    intro hr
    apply hsep_B
    refine hr.mono ?_
    intro a b hab
    rcases hab with ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · exact ⟨hadj, Or.inl ⟨i, Or.inl (by omega), heq⟩⟩
    · exact ⟨hadj, Or.inr ⟨i, Or.inl (by omega), heq⟩⟩
  exact cycles_ratio_le G σ σ' hσ hσ' v ⟨u, hadj_vu⟩
    (fun x hx => by dsimp only [σ']; rw [Function.update_of_ne hx])
    hsep_H1 (by dsimp only [σ']; rw [Function.update_self]; simp)

lemma bridges_charge_le_relPotential (G : SimpleGraph V) (σ' : V → Fin 2 → V) (S : Finset V)
    (bridgeEnd : Sym2 V → V)
    (hbe_spec : ∀ e ∈ (bridges (prefixGraph G σ' 2)).filter (fun e => e ∉ (augBase G σ' S).edgeFinset),
      let H2 := prefixGraph G σ' 2
      let m := leader (fun _ => 0) H2 (bridgeEnd e)
      ∃ u : V, e = s(bridgeEnd e, u) ∧ (H2.deleteEdges {e}).Reachable u m ∧
        ¬ (H2.deleteEdges {e}).Reachable (bridgeEnd e) m) :
    ∑ e ∈ (bridges (prefixGraph G σ' 2)).filter (fun e => e ∉ (augBase G σ' S).edgeFinset),
      relDeg G σ' S (bridgeEnd e) ≤
      relPotential G σ' S (augBase G σ' S) := by
  let H2 := prefixGraph G σ' 2
  let Bplus := augBase G σ' S
  let w := relDeg G σ' S
  let Br := (bridges H2).filter (fun e => e ∉ Bplus.edgeFinset)
  have hinj : ∀ e₁ ∈ Br, ∀ e₂ ∈ Br,
      Bplus.connectedComponentMk (bridgeEnd e₁) = Bplus.connectedComponentMk (bridgeEnd e₂) →
      e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hcomp
    by_contra hne
    have hrB : Bplus.Reachable (bridgeEnd e₁) (bridgeEnd e₂) :=
      SimpleGraph.ConnectedComponent.exact hcomp
    have hB_le_H2 : ∀ e ∈ Br, Bplus ≤ H2.deleteEdges {e} := by
      intro e he a b hab
      rw [SimpleGraph.deleteEdges_adj]
      have he_not : e ∉ Bplus.edgeFinset := (Finset.mem_filter.1 he).2
      refine ⟨?_, fun h => he_not (h ▸ SimpleGraph.mem_edgeFinset.2 hab)⟩
      rcases hab with hB | hAug
      · rcases hB with ⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · exact ⟨hadjG, Or.inl ⟨i, by rcases hi with h0 | ⟨h1, _⟩ <;> omega, heq⟩⟩
        · exact ⟨hadjG, Or.inr ⟨i, by rcases hi with h0 | ⟨h1, _⟩ <;> omega, heq⟩⟩
      · rw [SimpleGraph.fromEdgeSet_adj] at hAug
        rcases hAug with ⟨⟨x, _, hadjG, _, heq⟩, _⟩
        have hrc : reservedChoice σ' S x = σ' x 1 := by
          by_cases hxR : x ∈ reserved σ' S
          · simp [reservedChoice, hxR]
          · exfalso; simp [reservedChoice, hxR] at hadjG
        rw [hrc] at hadjG heq
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadjG, Or.inl ⟨1, by simp, rfl⟩⟩
        · exact ⟨hadjG.symm, Or.inr ⟨1, by simp, rfl⟩⟩
    have hm_eq : leader (fun _ => 0) H2 (bridgeEnd e₁) = leader (fun _ => 0) H2 (bridgeEnd e₂) := by
      apply leader_congr_13
      exact hrB.mono (fun a b hab => (hB_le_H2 e₁ he₁ hab).1)
    obtain ⟨u₁, he₁_eq, hu₁m, hv₁m⟩ := hbe_spec e₁ he₁
    obtain ⟨u₂, he₂_eq, hu₂m, hv₂m⟩ := hbe_spec e₂ he₂
    rw [hm_eq] at hu₁m hv₁m
    let m := leader (fun _ => 0) H2 (bridgeEnd e₂)
    have h_not_u1_e2 : ¬ (H2.deleteEdges {e₂}).Reachable u₁ m := by
      intro hu1_e2
      have hv1_e2 : (H2.deleteEdges {e₂}).Reachable (bridgeEnd e₁) m := by
        have h1 : (H2.deleteEdges {e₂}).Adj (bridgeEnd e₁) u₁ := by
          rw [SimpleGraph.deleteEdges_adj]
          have he₁_H2 : e₁ ∈ H2.edgeFinset := (mem_bridges_iff_13 H2 e₁).1 (Finset.mem_filter.1 he₁).1 |>.1
          refine ⟨?_, fun h => hne (by rw [← he₁_eq] at h; exact h)⟩
          rw [he₁_eq, SimpleGraph.mem_edgeFinset] at he₁_H2; exact he₁_H2
        exact (SimpleGraph.Adj.reachable h1).trans hu1_e2
      have hv2_e2 : (H2.deleteEdges {e₂}).Reachable (bridgeEnd e₂) m :=
        (hrB.symm.mono (hB_le_H2 e₂ he₂)).trans hv1_e2
      exact hv₂m hv2_e2
    have h_not_u2_e1 : ¬ (H2.deleteEdges {e₁}).Reachable u₂ m := by
      intro hu2_e1
      have hv2_e1 : (H2.deleteEdges {e₁}).Reachable (bridgeEnd e₂) m := by
        have h2 : (H2.deleteEdges {e₁}).Adj (bridgeEnd e₂) u₂ := by
          rw [SimpleGraph.deleteEdges_adj]
          have he₂_H2 : e₂ ∈ H2.edgeFinset := (mem_bridges_iff_13 H2 e₂).1 (Finset.mem_filter.1 he₂).1 |>.1
          refine ⟨?_, fun h => hne (by rw [← he₂_eq] at h; exact h.symm)⟩
          rw [he₂_eq, SimpleGraph.mem_edgeFinset] at he₂_H2; exact he₂_H2
        exact (SimpleGraph.Adj.reachable h2).trans hu2_e1
      have hv1_e1 : (H2.deleteEdges {e₁}).Reachable (bridgeEnd e₁) m :=
        (hrB.mono (hB_le_H2 e₁ he₁)).trans hv2_e1
      exact hv₁m hv1_e1
    -- Any walk from `u₁` to `m` in `H2.deleteEdges {e₁}` must use `e₂` (else `(H2.deleteEdges {e₂}).Reachable u₁ m`),
    -- so its suffix after `e₂` gives a walk from `u₂` or `bridgeEnd e₂` to `m` avoiding `e₁`.
    obtain ⟨q⟩ := hu₁m
    have hq_uses_e2 : ∀ {a b : V} (q : (H2.deleteEdges {e₁}).Walk a b), b = m →
        ¬ (H2.deleteEdges {e₂}).Reachable a m → False := by
      intro a b q hb hna
      induction q with
      | nil => exact hna (hb ▸ SimpleGraph.Reachable.refl _)
      | @cons x y z hxy q' ih =>
        by_cases hxe2 : s(x, y) = e₂
        · subst hb
          have havoid : (H2.deleteEdges {e₁}).Reachable y m := q'.reachable
          rcases Sym2.eq_iff.1 (hxe2.trans he₂_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h_not_u2_e1 havoid
          · exact hv₁m ((hrB.mono (hB_le_H2 e₁ he₁)).trans havoid)
        · apply ih hb
          intro hy
          have hxy2 : (H2.deleteEdges {e₂}).Adj x y := by
            rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
            exact ⟨hxy.1, fun h => hxe2 (by simpa using h)⟩
          exact hna ((SimpleGraph.Adj.reachable hxy2).trans hy)
    exact hq_uses_e2 q rfl h_not_u1_e2
  calc ∑ e ∈ Br, w (bridgeEnd e)
      = ∑ C ∈ Br.image (fun e => Bplus.connectedComponentMk (bridgeEnd e)),
          ∑ e ∈ Br.filter (fun e => Bplus.connectedComponentMk (bridgeEnd e) = C), w (bridgeEnd e) :=
        (Finset.sum_fiberwise_of_maps_to (s := Br)
          (t := Br.image (fun e => Bplus.connectedComponentMk (bridgeEnd e)))
          (g := fun e => Bplus.connectedComponentMk (bridgeEnd e))
          (f := fun e => w (bridgeEnd e))
          (fun _ h => Finset.mem_image_of_mem _ h)).symm
    _ ≤ ∑ C ∈ Br.image (fun e => Bplus.connectedComponentMk (bridgeEnd e)),
          (compVerts Bplus C).sup w := by
        apply Finset.sum_le_sum
        intro C _
        by_cases hne : (Br.filter (fun e => Bplus.connectedComponentMk (bridgeEnd e) = C)).Nonempty
        · obtain ⟨e₀, he₀⟩ := hne
          have hsub : Br.filter (fun e => Bplus.connectedComponentMk (bridgeEnd e) = C) = {e₀} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton] at he₀ ⊢
            exact ⟨fun h => hinj e h.1 e₀ he₀.1 (h.2.trans he₀.2.symm),
                   fun h => h ▸ he₀⟩
          rw [hsub, Finset.sum_singleton]
          apply Finset.le_sup
          rw [compVerts, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 he₀).2⟩
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
          exact Nat.zero_le _
    _ ≤ ∑ C : Bplus.ConnectedComponent, (compVerts Bplus C).sup w :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = relPotential G σ' S (augBase G σ' S) := by
        dsimp only [Bplus, w]; unfold relPotential compPotential; convert rfl

end OrderedHelpers

end Lemma13Helpers

open TwoChoicesSuffice.KOut in
set_option maxHeartbeats 400000 in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    (1 / 14 : ℝ) * kOutExpect G 2 (fun σ => (crossingCount G (prefixGraph G σ 2) : ℝ)) ≤
      (241 / 80 : ℝ) * markedExpect G (fun σ S => (relPotential G σ S (augBase G σ S) : ℝ)) := by
  have hne_out : (outcomes G 2).Nonempty := outcomes_nonempty G 2
  have hcard_pos : (0 : ℝ) < ((outcomes G 2).card : ℝ) :=
    Nat.cast_pos.2 (Finset.Nonempty.card_pos hne_out)
  -- Order full `H^2(σ)`-components by their `π`-maximum (`leader (fun _ => 0)`)
  have hdesig : ∀ (σ : V → Fin 2 → V) (e : Sym2 V), e ∈ crossingEdges G (prefixGraph G σ 2) →
      ∃! p : V × V, e = s(p.1, p.2) ∧
        leader (fun _ => 0) (prefixGraph G σ 2) p.1 <
        leader (fun _ => 0) (prefixGraph G σ 2) p.2 := by
    intro σ e he
    obtain ⟨heG, hsep⟩ := (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 heG)
      have hne_L : leader (fun _ => 0) (prefixGraph G σ 2) a ≠
          leader (fun _ => 0) (prefixGraph G σ 2) b := by
        intro hL
        apply hsep a b rfl
        have r1 := Lemma13Helpers.reachable_leader_13 (fun _ => 0) (prefixGraph G σ 2) a
        have r2 := Lemma13Helpers.reachable_leader_13 (fun _ => 0) (prefixGraph G σ 2) b
        exact r1.trans (hL ▸ r2.symm)
      rcases lt_or_gt_of_ne hne_L with hlt | hgt
      · refine ⟨(a, b), ⟨rfl, hlt⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨hxy, hlt'⟩
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (hlt.trans hlt') (lt_irrefl _)
      · refine ⟨(b, a), ⟨Sym2.eq_swap, hgt⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨hxy, hlt'⟩
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (hgt.trans hlt') (lt_irrefl _)
        · rfl
  let getDesig (σ : V → Fin 2 → V) {e : Sym2 V} (he : e ∈ crossingEdges G (prefixGraph G σ 2)) :
      { p : V × V // e = s(p.1, p.2) ∧
        leader (fun _ => 0) (prefixGraph G σ 2) p.1 <
        leader (fun _ => 0) (prefixGraph G σ 2) p.2 } :=
    ⟨Classical.choose (hdesig σ e he), (Classical.choose_spec (hdesig σ e he)).1⟩
  -- Step 1: Lower bound `(3/40) * ∑_σ crossingCount` by sum over eligible `(σ, c, e)`
  have hLHS_le : (3 / 40 : ℝ) * ∑ σ ∈ outcomes G 2, (crossingCount G (prefixGraph G σ 2) : ℝ) ≤
      ∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
          (((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
            if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
            else False).card : ℝ)) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ hσ
    have hZ_pos : (0 : ℝ) < (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
      unfold numColorings
      exact Nat.cast_pos.2 (Finset.Nonempty.card_pos (properColorings_prefixOne_nonempty G σ))
    rw [le_div_iff₀ hZ_pos]
    let Elig : Finset ((_ : Sym2 V) × (V → Fin 10)) :=
      (crossingEdges G (prefixGraph G σ 2)).sigma fun e =>
        (properColorings 10 (prefixGraph G σ 1)).filter fun c =>
          if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
            (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
          else False
    have hElig_ge : (3 / 40 : ℝ) * (crossingCount G (prefixGraph G σ 2) : ℝ) *
        (numColorings 10 (prefixGraph G σ 1) : ℝ) ≤ (Elig.card : ℝ) := by
      unfold crossingCount
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      rw [Finset.mul_sum, Finset.sum_mul]
      push_cast
      dsimp only [Elig]
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e he
      simp only [mul_one, dif_pos he]
      have heG : e ∈ G.edgeFinset := (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he |>.1
      have hadj : G.Adj (getDesig σ he).1.1 (getDesig σ he).1.2 := by
        have h := heG
        rw [(getDesig σ he).2.1, SimpleGraph.mem_edgeFinset] at h
        exact h
      convert Lemma13Helpers.eligible_prob_ge G σ hσ hadj using 2 <;>
        first | rfl | congr 2
    have hElig_eq : (Elig.card : ℝ) = ∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        (((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
          if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
            (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
          else False).card : ℝ) := by
      have hnat : Elig.card = ∑ c ∈ properColorings 10 (prefixGraph G σ 1),
          ((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
            if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
            else False).card := by
        simp only [Elig, Finset.card_sigma, Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    exact hElig_eq ▸ hElig_ge
  -- Step 2: Partition eligible `(σ, c, e)` into `Eta`, `Rot`, `Norm`
  let EtaSet (σ : V → Fin 2 → V) (c : V → Fin 10) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ 2)).filter fun e =>
      if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
        (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c ∧
        leader (relDeg G σ (zeroSet c)) (augBase G σ (zeroSet c)) (getDesig σ he).1.1 =
          (getDesig σ he).1.1
      else False
  let RotSet (σ : V → Fin 2 → V) (c : V → Fin 10) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ 2)).filter fun e =>
      if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
        (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c ∧
        leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (getDesig σ he).1.1 =
          (getDesig σ he).1.1 ∧
        leader (relDeg G σ (zeroSet c)) (augBase G σ (zeroSet c)) (getDesig σ he).1.1 ≠
          (getDesig σ he).1.1
      else False
  let NormSet (σ : V → Fin 2 → V) (c : V → Fin 10) : Finset (Sym2 V) :=
    (crossingEdges G (prefixGraph G σ 2)).filter fun e =>
      if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
        (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c ∧
        leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (getDesig σ he).1.1 ≠
          (getDesig σ he).1.1
      else False
  have hpart : ∀ σ c,
      (((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
        if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
          (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
        else False).card : ℝ) ≤
      ((EtaSet σ c).card : ℝ) + ((RotSet σ c).card : ℝ) + ((NormSet σ c).card : ℝ) := by
    intro σ c
    have hsub : ((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
        if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
          (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
        else False) ⊆ EtaSet σ c ∪ RotSet σ c ∪ NormSet σ c := by
      intro e he
      rw [Finset.mem_union, Finset.mem_union]
      rw [Finset.mem_filter] at he
      rcases he with ⟨he_cross, hcond⟩
      rw [dif_pos he_cross] at hcond
      by_cases hBp : leader (relDeg G σ (zeroSet c)) (augBase G σ (zeroSet c)) (getDesig σ he_cross).1.1 =
          (getDesig σ he_cross).1.1
      · left; left
        exact Finset.mem_filter.2 ⟨he_cross, by rw [dif_pos he_cross]; exact ⟨hcond.1, hcond.2, hBp⟩⟩
      · by_cases hB : leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (getDesig σ he_cross).1.1 =
            (getDesig σ he_cross).1.1
        · left; right
          exact Finset.mem_filter.2 ⟨he_cross, by rw [dif_pos he_cross]; exact ⟨hcond.1, hcond.2, hB, hBp⟩⟩
        · right
          exact Finset.mem_filter.2 ⟨he_cross, by rw [dif_pos he_cross]; exact ⟨hcond.1, hcond.2, hB⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- Step 3: Bound `EtaSet σ c` by `relPotential G σ (zeroSet c) (augBase G σ (zeroSet c))`
  have heta_le : ∀ σ c, (EtaSet σ c).card ≤ relPotential G σ (zeroSet c) (augBase G σ (zeroSet c)) := by
    intro σ c
    let Bplus := augBase G σ (zeroSet c)
    let w := relDeg G σ (zeroSet c)
    -- Group `EtaSet σ c` by `Bplus.leader` of `v`
    have hsum_le : (EtaSet σ c).card ≤
        ∑ C : Bplus.ConnectedComponent, (compVerts Bplus C).sup w := by
      have hcard_eq : (EtaSet σ c).card =
          ∑ C ∈ (EtaSet σ c).image (fun e =>
            if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              Bplus.connectedComponentMk (getDesig σ he).1.1
            else Bplus.connectedComponentMk e.out.1),
            ((EtaSet σ c).filter fun e =>
              (if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
                Bplus.connectedComponentMk (getDesig σ he).1.1
              else Bplus.connectedComponentMk e.out.1) = C).card :=
        Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem _ he)
      rw [hcard_eq]
      have hfib_le : ∀ C ∈ (EtaSet σ c).image (fun e =>
            if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              Bplus.connectedComponentMk (getDesig σ he).1.1
            else Bplus.connectedComponentMk e.out.1),
          ((EtaSet σ c).filter fun e =>
            (if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              Bplus.connectedComponentMk (getDesig σ he).1.1
            else Bplus.connectedComponentMk e.out.1) = C).card ≤
          (compVerts Bplus C).sup w := by
        intro C hC
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 hC
        have he₀_cross := (Finset.mem_filter.1 he₀).1
        have he₀_cond := (Finset.mem_filter.1 he₀).2
        rw [dif_pos he₀_cross] at he₀_cond ⊢
        let v₀ := (getDesig σ he₀_cross).1.1
        have hv₀R : v₀ ∈ reserved σ (zeroSet c) := he₀_cond.1
        have hv₀L : leader w Bplus v₀ = v₀ := he₀_cond.2.2
        have hfib_inj : ((EtaSet σ c).filter fun e =>
            (if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
              Bplus.connectedComponentMk (getDesig σ he).1.1
            else Bplus.connectedComponentMk e.out.1) =
              Bplus.connectedComponentMk v₀).card ≤ w v₀ := by
          let Uv₀ := Finset.univ.filter fun u => G.Adj v₀ u ∧ u ∉ zeroSet c
          have hw_eq : Uv₀.card = w v₀ := by
            simp only [Uv₀, w, relDeg, hv₀R, if_true]; convert rfl
          rw [← hw_eq]
          refine Finset.card_le_card_of_injOn
            (fun e => if he : e ∈ crossingEdges G (prefixGraph G σ 2) then (getDesig σ he).1.2 else v₀)
            ?_ ?_
          · intro e he
            have he' := Finset.mem_filter.1 he
            have he_cross := (Finset.mem_filter.1 he'.1).1
            have he_cond := (Finset.mem_filter.1 he'.1).2
            simp only [dif_pos he_cross] at he_cond
            have hcomp_eq : Bplus.connectedComponentMk (getDesig σ he_cross).1.1 =
                Bplus.connectedComponentMk v₀ := by
              simpa [dif_pos he_cross] using he'.2
            have hv_eq : (getDesig σ he_cross).1.1 = v₀ := by
              have hr := SimpleGraph.ConnectedComponent.exact hcomp_eq
              rw [← he_cond.2.2, ← hv₀L]
              exact Lemma13Helpers.leader_congr_13 w Bplus hr
            simp only [dif_pos he_cross]
            have heG : e ∈ G.edgeFinset := (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he_cross |>.1
            have hadj : G.Adj v₀ (getDesig σ he_cross).1.2 := by
              rw [(getDesig σ he_cross).2.1, hv_eq, SimpleGraph.mem_edgeFinset] at heG
              exact heG
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, he_cond.2.1⟩)
          · intro e₁ he₁ e₂ he₂ hu_eq
            have he₁' := Finset.mem_filter.1 he₁
            have he₂' := Finset.mem_filter.1 he₂
            have h1c := (Finset.mem_filter.1 he₁'.1).1
            have h2c := (Finset.mem_filter.1 he₂'.1).1
            have h1_cond := (Finset.mem_filter.1 he₁'.1).2
            have h2_cond := (Finset.mem_filter.1 he₂'.1).2
            rw [dif_pos h1c] at h1_cond
            rw [dif_pos h2c] at h2_cond
            have hv1 : (getDesig σ h1c).1.1 = v₀ := by
              have hcomp_eq : Bplus.connectedComponentMk (getDesig σ h1c).1.1 =
                  Bplus.connectedComponentMk v₀ := by simpa [dif_pos h1c] using he₁'.2
              rw [← h1_cond.2.2, ← hv₀L]
              exact Lemma13Helpers.leader_congr_13 w Bplus (SimpleGraph.ConnectedComponent.exact hcomp_eq)
            have hv2 : (getDesig σ h2c).1.1 = v₀ := by
              have hcomp_eq : Bplus.connectedComponentMk (getDesig σ h2c).1.1 =
                  Bplus.connectedComponentMk v₀ := by simpa [dif_pos h2c] using he₂'.2
              rw [← h2_cond.2.2, ← hv₀L]
              exact Lemma13Helpers.leader_congr_13 w Bplus (SimpleGraph.ConnectedComponent.exact hcomp_eq)
            simp only [dif_pos h1c, dif_pos h2c] at hu_eq
            rw [(getDesig σ h1c).2.1, (getDesig σ h2c).2.1, hv1, hv2, hu_eq]
        refine hfib_inj.trans (Finset.le_sup ?_)
        rw [compVerts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl⟩
      calc ∑ C ∈ _, _ ≤ ∑ C ∈ _, (compVerts Bplus C).sup w := Finset.sum_le_sum hfib_le
        _ ≤ ∑ C : Bplus.ConnectedComponent, (compVerts Bplus C).sup w :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    unfold relPotential compPotential
    convert hsum_le
  -- Step 4: Define `bridgeEnd` on bridges of `H^2(σ')` and bound `Rot` and `Norm` sums via injection
  have hbr_desig : ∀ (σ' : V → Fin 2 → V) (e : Sym2 V), e ∈ bridges (prefixGraph G σ' 2) →
      ∃ p : V × V, e = s(p.1, p.2) ∧
        ((prefixGraph G σ' 2).deleteEdges {e}).Reachable p.2
          (leader (fun _ => 0) (prefixGraph G σ' 2) p.1) ∧
        ¬ ((prefixGraph G σ' 2).deleteEdges {e}).Reachable p.1
          (leader (fun _ => 0) (prefixGraph G σ' 2) p.1) := by
    intro σ' e he
    obtain ⟨he_mem, hbr⟩ := (Lemma13Helpers.mem_bridges_iff_13 (prefixGraph G σ' 2) e).1 he
    induction e using Sym2.ind with
    | _ a b =>
      let H2 := prefixGraph G σ' 2
      have hadj : H2.Adj a b := SimpleGraph.mem_edgeFinset.1 he_mem
      have hsep : ¬ (H2.deleteEdges {s(a, b)}).Reachable a b := by
        rw [SimpleGraph.isBridge_iff] at hbr
        exact hbr
      let m := leader (fun _ => 0) H2 a
      have hm_eq : leader (fun _ => 0) H2 b = m :=
        (Lemma13Helpers.leader_congr_13 (fun _ => 0) H2 (SimpleGraph.Adj.reachable hadj)).symm
      have ha_reach : H2.Reachable a m := Lemma13Helpers.reachable_leader_13 (fun _ => 0) H2 a
      have hgen : ∀ {x y : V} (q : H2.Walk x y), y = m →
          (H2.deleteEdges {s(a, b)}).Reachable x m ∨
          (H2.deleteEdges {s(a, b)}).Reachable a m ∨
          (H2.deleteEdges {s(a, b)}).Reachable b m := by
        intro x y q hy_eq
        induction q with
        | nil => subst hy_eq; exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons x y z hxy q' ih =>
          rcases ih hy_eq with hy | ha | hb
          · by_cases hxe : s(x, y) = s(a, b)
            · rcases Sym2.eq_iff.1 hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr hy)
              · exact Or.inr (Or.inl hy)
            · refine Or.inl (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hy)
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hxy, fun h => hxe (by simpa using h)⟩
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr hb)
      obtain ⟨q⟩ := ha_reach
      have hex : (H2.deleteEdges {s(a, b)}).Reachable a m ∨
          (H2.deleteEdges {s(a, b)}).Reachable b m := by
        rcases hgen q rfl with h | h | h
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      rcases hex with ha | hb
      · have hnb : ¬ (H2.deleteEdges {s(a, b)}).Reachable b m := fun hb =>
          hsep (ha.trans hb.symm)
        exact ⟨(b, a), Sym2.eq_swap, hm_eq ▸ ha, hm_eq ▸ hnb⟩
      · have hna : ¬ (H2.deleteEdges {s(a, b)}).Reachable a m := fun ha =>
          hsep (ha.trans hb.symm)
        exact ⟨(a, b), rfl, hb, hna⟩
  let bridgeEnd (σ' : V → Fin 2 → V) (e : Sym2 V) : V :=
    if he : e ∈ bridges (prefixGraph G σ' 2) then (Classical.choose (hbr_desig σ' e he)).1
    else e.out.1
  have hbe_spec : ∀ (σ' : V → Fin 2 → V) (e : Sym2 V) (he : e ∈ bridges (prefixGraph G σ' 2)),
      let H2 := prefixGraph G σ' 2
      let m := leader (fun _ => 0) H2 (bridgeEnd σ' e)
      ∃ u : V, e = s(bridgeEnd σ' e, u) ∧ (H2.deleteEdges {e}).Reachable u m ∧
        ¬ (H2.deleteEdges {e}).Reachable (bridgeEnd σ' e) m := by
    intro σ' e hbr
    have hspec := Classical.choose_spec (hbr_desig σ' e hbr)
    refine ⟨(Classical.choose (hbr_desig σ' e hbr)).2, ?_, ?_, ?_⟩
    · simp only [bridgeEnd, dif_pos hbr]; exact hspec.1
    · simp only [bridgeEnd, dif_pos hbr]; exact hspec.2.1
    · simp only [bridgeEnd, dif_pos hbr]; exact hspec.2.2
  -- Target finset of `(σ', c, e, g)` where `e ∈ Br(H^2(σ')) \ E(B⁺(σ', S))`, `bridgeEnd σ' e ∈ R(σ', S)`, `g ∈ choiceSet G (bridgeEnd σ' e)`, `g ∉ S`
  let Target (σ' : V → Fin 2 → V) (c : V → Fin 10) : Finset ((_ : Sym2 V) × V) :=
    ((bridges (prefixGraph G σ' 2)).filter (fun e => e ∉ (augBase G σ' (zeroSet c)).edgeFinset)).sigma fun e =>
      (Finset.univ.filter fun g => bridgeEnd σ' e ∈ reserved σ' (zeroSet c) ∧
        G.Adj (bridgeEnd σ' e) g ∧ g ∉ zeroSet c)
  have hTarget_le : ∀ σ' c, (Target σ' c).card ≤ relPotential G σ' (zeroSet c) (augBase G σ' (zeroSet c)) := by
    intro σ' c
    dsimp only [Target]
    rw [Finset.card_sigma]
    have hle_sum : ∑ e ∈ (bridges (prefixGraph G σ' 2)).filter (fun e => e ∉ (augBase G σ' (zeroSet c)).edgeFinset),
        (Finset.univ.filter fun g => bridgeEnd σ' e ∈ reserved σ' (zeroSet c) ∧
          G.Adj (bridgeEnd σ' e) g ∧ g ∉ zeroSet c).card ≤
        ∑ e ∈ (bridges (prefixGraph G σ' 2)).filter (fun e => e ∉ (augBase G σ' (zeroSet c)).edgeFinset),
          relDeg G σ' (zeroSet c) (bridgeEnd σ' e) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases hvR : bridgeEnd σ' e ∈ reserved σ' (zeroSet c)
      · simp only [hvR, true_and, relDeg, if_true]; convert le_rfl
      · simp [hvR]
    exact hle_sum.trans (Lemma13Helpers.bridges_charge_le_relPotential G σ' (zeroSet c) (bridgeEnd σ')
      (fun e he => hbe_spec σ' e (Finset.mem_filter.1 he).1))
  -- Full sets `RotAll` and `NormAll` over `(σ, c, e)` and `TargetAll` over `(σ', c, e, g)`
  let RotAll : Finset ((_ : V → Fin 2 → V) × (_ : V → Fin 10) × Sym2 V) :=
    (outcomes G 2).sigma fun σ =>
      (properColorings 10 (prefixGraph G σ 1)).sigma fun c => RotSet σ c
  let NormAll : Finset ((_ : V → Fin 2 → V) × (_ : V → Fin 10) × Sym2 V) :=
    (outcomes G 2).sigma fun σ =>
      (properColorings 10 (prefixGraph G σ 1)).sigma fun c => NormSet σ c
  let TargetAll : Finset ((_ : V → Fin 2 → V) × (_ : V → Fin 10) × (_ : Sym2 V) × V) :=
    (outcomes G 2).sigma fun σ' =>
      (properColorings 10 (prefixGraph G σ' 1)).sigma fun c => Target σ' c
  -- Common structural helper for both Rot and Norm switches
  have hbridge_after_switch : ∀ (σ σ' : V → Fin 2 → V) (c : V → Fin 10) (e : Sym2 V)
      (he : e ∈ crossingEdges G (prefixGraph G σ 2))
      (hσ : σ ∈ outcomes G 2)
      (hsub_del : (prefixGraph G σ' 2).deleteEdges {e} ≤ prefixGraph G σ 2)
      (he_in_H2 : e ∈ (prefixGraph G σ' 2).edgeFinset)
      (hcomp_u : ∀ x, (prefixGraph G σ 2).Reachable (getDesig σ he).1.2 x →
        ((prefixGraph G σ' 2).deleteEdges {e}).Reachable (getDesig σ he).1.2 x),
      e ∈ bridges (prefixGraph G σ' 2) ∧ bridgeEnd σ' e = (getDesig σ he).1.1 := by
    intro σ σ' c e he hσ hsub_del he_in_H2 hcomp_u
    set v := (getDesig σ he).1.1
    set u := (getDesig σ he).1.2
    have hsep : ¬ (prefixGraph G σ 2).Reachable v u :=
      (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he |>.2 v u (getDesig σ he).2.1
    have hbr : (prefixGraph G σ' 2).IsBridge e := by
      rw [(getDesig σ he).2.1, SimpleGraph.isBridge_iff]
      intro hr
      rw [← (getDesig σ he).2.1] at hr
      exact hsep (hr.mono hsub_del)
    have he_br : e ∈ bridges (prefixGraph G σ' 2) :=
      (Lemma13Helpers.mem_bridges_iff_13 _ e).2 ⟨he_in_H2, hbr⟩
    refine ⟨he_br, ?_⟩
    -- Show `bridgeEnd σ' e = v`: `u`'s `H^2(σ')`-side contains `leader (fun _ => 0) (H^2(σ)) u`,
    -- which is strictly greater than every vertex on `v`'s `H^2(σ') \ {e}`-side!
    obtain ⟨u', he_eq, hu'm, hv'm⟩ := hbe_spec σ' e he_br
    set v' := bridgeEnd σ' e
    rcases Sym2.eq_iff.1 ((getDesig σ he).2.1.symm.trans he_eq) with ⟨hvv, _⟩ | ⟨hvu, huv⟩
    · exact hvv.symm
    · exfalso
      -- Here `v' = u` and `u' = v`!
      -- `v'` (`= u`) cannot reach `m'` in `H^2(σ') \ {e}`, while `u'` (`= v`) reaches `m'` in `H^2(σ') \ {e}`.
      let H2 := prefixGraph G σ 2
      let H2' := prefixGraph G σ' 2
      let m_u := leader (fun _ => 0) H2 u
      let m_v := leader (fun _ => 0) H2 v
      have hm_lt : m_v < m_u := (getDesig σ he).2.2
      have hm_u_reach : (H2'.deleteEdges {e}).Reachable u m_u :=
        hcomp_u m_u (Lemma13Helpers.reachable_leader_13 (fun _ => 0) H2 u)
      have hm'_le : m_u ≤ leader (fun _ => 0) H2' v' := by
        have hr_H2' : H2'.Reachable u m_u :=
          hm_u_reach.mono (fun a b hab => (SimpleGraph.deleteEdges_adj.1 hab).1)
        have hrk : rankKey (fun _ => 0) m_u ≤ rankKey (fun _ => 0) (leader (fun _ => 0) H2' v') :=
          huv ▸ Lemma13Helpers.rankKey_le_leader_13 (fun _ => 0) H2' hr_H2'
        change toLex (0, m_u) ≤ toLex (0, leader (fun _ => 0) H2' v') at hrk
        exact (Prod.Lex.le_iff.1 hrk).elim (fun h => absurd h (lt_irrefl 0)) (fun h => h.2)
      have hm'_in_v : H2.Reachable v (leader (fun _ => 0) H2' v') := by
        have hr1 : (H2'.deleteEdges {e}).Reachable (getDesig σ he).1.1 (leader (fun _ => 0) H2' v') :=
          hvu.symm ▸ hu'm
        exact hr1.mono hsub_del
      have hm'_le_mv : leader (fun _ => 0) H2' v' ≤ m_v := by
        have hrk := Lemma13Helpers.rankKey_le_leader_13 (fun _ => 0) H2 hm'_in_v
        change toLex (0, leader (fun _ => 0) H2' v') ≤ toLex (0, m_v) at hrk
        exact (Prod.Lex.le_iff.1 hrk).elim (fun h => absurd h (lt_irrefl 0)) (fun h => h.2)
      exact absurd hm_lt (not_lt_of_ge (hm'_le.trans hm'_le_mv))
  -- Bound NormAll weight sum by `∑ TargetAll`
  have hNorm_le : ∑ x ∈ NormAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) ≤
      ∑ y ∈ TargetAll, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
    let fN : (_ : V → Fin 2 → V) × (_ : V → Fin 10) × Sym2 V →
        (_ : V → Fin 2 → V) × (_ : V → Fin 10) × (_ : Sym2 V) × V := fun ⟨σ, c, e⟩ =>
      if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
        let v := (getDesig σ he).1.1
        let u := (getDesig σ he).1.2
        ⟨Function.update σ v (Function.update (σ v) 1 u), ⟨c, ⟨e, σ v 1⟩⟩⟩
      else ⟨σ, ⟨c, ⟨e, e.out.1⟩⟩⟩
    have hfN_prop : ∀ x ∈ NormAll, ∃ (σ : V → Fin 2 → V) (c : V → Fin 10) (e : Sym2 V)
        (he : e ∈ crossingEdges G (prefixGraph G σ 2)),
        x = ⟨σ, c, e⟩ ∧ fN x ∈ TargetAll ∧ bridgeEnd (fN x).1 e = (getDesig σ he).1.1 ∧
        prefixGraph G (fN x).1 1 = prefixGraph G σ 1 := by
      rintro ⟨σ, c, e⟩ hx
      rw [Finset.mem_sigma] at hx
      rcases hx with ⟨hσ, hce⟩
      rw [Finset.mem_sigma, Finset.mem_filter] at hce
      rcases hce with ⟨hc, he_cross, hcond⟩
      rw [dif_pos he_cross] at hcond
      rcases hcond with ⟨hvR, huS, hnotB⟩
      set v := (getDesig σ he_cross).1.1
      set u := (getDesig σ he_cross).1.2
      have hvu_e : e = s(v, u) := (getDesig σ he_cross).2.1
      have heG : e ∈ G.edgeFinset := (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he_cross |>.1
      have hadjG : G.Adj v u := by
        have h := heG; rw [hvu_e, SimpleGraph.mem_edgeFinset] at h; exact h
      have hsep : ¬ (prefixGraph G σ 2).Reachable v u :=
        (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he_cross |>.2 v u hvu_e
      let σ' := Function.update σ v (Function.update (σ v) 1 u)
      have hσ' : σ' ∈ outcomes G 2 := by
        rw [Lemma13Helpers.mem_outcomes_iff_13] at hσ ⊢
        intro a i
        by_cases hav : a = v
        · subst hav; dsimp only [σ']; rw [Function.update_self]
          by_cases hi1 : i = 1
          · subst hi1; rw [Function.update_self]; exact Lemma13Helpers.mem_choiceSet_of_adj_13 G hadjG
          · rw [Function.update_of_ne hi1]; exact hσ v i
        · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
      have hpref1 : prefixGraph G σ' 1 = prefixGraph G σ 1 := by
        ext a b
        simp only [prefixGraph, choiceGraph]
        constructor <;> rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩ <;>
          have hi0 : i = 0 := by ext; omega
        · subst hi0; refine ⟨hadj, Or.inl ⟨0, hi, ?_⟩⟩
          by_cases hav : a = v
          · subst hav; dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (by simp)] at heq; exact heq
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq; exact heq
        · subst hi0; refine ⟨hadj, Or.inr ⟨0, hi, ?_⟩⟩
          by_cases hbv : b = v
          · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (by simp)] at heq; exact heq
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq; exact heq
        · subst hi0; refine ⟨hadj, Or.inl ⟨0, hi, ?_⟩⟩
          by_cases hav : a = v
          · subst hav; dsimp only [σ']; rw [Function.update_self, Function.update_of_ne (by simp)]; exact heq
          · dsimp only [σ']; rw [Function.update_of_ne hav]; exact heq
        · subst hi0; refine ⟨hadj, Or.inr ⟨0, hi, ?_⟩⟩
          by_cases hbv : b = v
          · subst hbv; dsimp only [σ']; rw [Function.update_self, Function.update_of_ne (by simp)]; exact heq
          · dsimp only [σ']; rw [Function.update_of_ne hbv]; exact heq
      have hsub_del : (prefixGraph G σ' 2).deleteEdges {e} ≤ prefixGraph G σ 2 := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rcases hab with ⟨⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
        · by_cases hav : a = v
          · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            by_cases hi1 : i = 1
            · subst hi1; rw [Function.update_self] at heq
              exfalso; apply hne_e; rw [hvu_e, ← heq]; exact rfl
            · rw [Function.update_of_ne hi1] at heq; exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq; exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
        · by_cases hbv : b = v
          · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            by_cases hi1 : i = 1
            · subst hi1; rw [Function.update_self] at heq
              exfalso; apply hne_e; rw [hvu_e, ← heq, Sym2.eq_swap]; exact rfl
            · rw [Function.update_of_ne hi1] at heq; exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq; exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
      have he_in_H2 : e ∈ (prefixGraph G σ' 2).edgeFinset := by
        rw [hvu_e, SimpleGraph.mem_edgeFinset]
        exact ⟨hadjG, Or.inl ⟨1, by simp, by dsimp only [σ']; rw [Function.update_self, Function.update_self]⟩⟩
      have hcomp_u : ∀ x, (prefixGraph G σ 2).Reachable u x →
          ((prefixGraph G σ' 2).deleteEdges {e}).Reachable u x := by
        intro x hx
        obtain ⟨q⟩ := hx
        have hq : ∀ {a b : V} (q : (prefixGraph G σ 2).Walk a b),
            (prefixGraph G σ 2).Reachable u a → ((prefixGraph G σ' 2).deleteEdges {e}).Reachable a b := by
          intro a b q ha
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q' ih =>
            have hy : (prefixGraph G σ 2).Reachable u y := ha.trans (SimpleGraph.Adj.reachable hxy)
            have hxv : x ≠ v := fun h => hsep (h ▸ ha.symm)
            have hyv : y ≠ v := fun h => hsep (h ▸ hy.symm)
            have hxy' : ((prefixGraph G σ' 2).deleteEdges {e}).Adj x y := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨?_, fun h => ?_⟩
              · rcases hxy with ⟨hadj_xy, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
                · exact ⟨hadj_xy, Or.inl ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hxv]; exact heq⟩⟩
                · exact ⟨hadj_xy, Or.inr ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hyv]; exact heq⟩⟩
              · rw [hvu_e] at h
                rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
            exact (SimpleGraph.Adj.reachable hxy').trans (ih hy)
        exact hq q (SimpleGraph.Reachable.refl _)
      obtain ⟨he_br, hbe_eq⟩ := hbridge_after_switch σ σ' c e he_cross hσ hsub_del he_in_H2 hcomp_u
      have hvS : v ∈ zeroSet c := (Lemma13Helpers.mem_reserved_iff_13 σ (zeroSet c) v).1 hvR |>.1
      have hres' : reserved σ' (zeroSet c) = reserved σ (zeroSet c) := by
        ext x
        rw [Lemma13Helpers.mem_reserved_iff_13, Lemma13Helpers.mem_reserved_iff_13]
        constructor
        · rintro ⟨hxS, hx1⟩
          refine ⟨hxS, ?_⟩
          by_cases hxv : x = v
          · rw [hxv]; exact (Lemma13Helpers.mem_reserved_iff_13 σ (zeroSet c) v).1 hvR |>.2
          · dsimp only [σ'] at hx1; rwa [Function.update_of_ne hxv] at hx1
        · rintro ⟨hxS, hx1⟩
          refine ⟨hxS, ?_⟩
          by_cases hxv : x = v
          · rw [hxv]; dsimp only [σ']; rw [Function.update_self, Function.update_self]; exact huS
          · dsimp only [σ']; rw [Function.update_of_ne hxv]; exact hx1
      have hrel' : relDeg G σ' (zeroSet c) = relDeg G σ (zeroSet c) := by
        funext x; unfold relDeg; rw [hres']
      have hbase' : baseGraph G σ' (zeroSet c) = baseGraph G σ (zeroSet c) := by
        ext a b
        simp only [baseGraph, choiceGraph]
        constructor <;> rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
          by_cases hav : a = v
          · subst hav
            have hi0 : i = 0 := by rcases hi with h0 | ⟨_, haS⟩; { ext; exact h0 }; { exact absurd hvS haS }
            subst hi0; dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (by simp)] at heq; exact heq
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq; exact heq
        · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
          by_cases hbv : b = v
          · subst hbv
            have hi0 : i = 0 := by rcases hi with h0 | ⟨_, hbS⟩; { ext; exact h0 }; { exact absurd hvS hbS }
            subst hi0; dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (by simp)] at heq; exact heq
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq; exact heq
        · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
          by_cases hav : a = v
          · subst hav
            have hi0 : i = 0 := by rcases hi with h0 | ⟨_, haS⟩; { ext; exact h0 }; { exact absurd hvS haS }
            subst hi0; dsimp only [σ']; rw [Function.update_self, Function.update_of_ne (by simp)]; exact heq
          · dsimp only [σ']; rw [Function.update_of_ne hav]; exact heq
        · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
          by_cases hbv : b = v
          · subst hbv
            have hi0 : i = 0 := by rcases hi with h0 | ⟨_, hbS⟩; { ext; exact h0 }; { exact absurd hvS hbS }
            subst hi0; dsimp only [σ']; rw [Function.update_self, Function.update_of_ne (by simp)]; exact heq
          · dsimp only [σ']; rw [Function.update_of_ne hbv]; exact heq
      have hnot_aug' : e ∉ (augBase G σ' (zeroSet c)).edgeFinset := by
        rw [hvu_e, SimpleGraph.mem_edgeFinset]
        unfold augBase augment
        rw [hrel', hbase']
        intro hmem
        rcases hmem with hB | hAug
        · rcases hB with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
          · exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inl ⟨i, by rcases hi with h0 | ⟨h1, _⟩ <;> omega, heq⟩⟩)
          · exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inr ⟨i, by rcases hi with h0 | ⟨h1, _⟩ <;> omega, heq⟩⟩)
        · rw [SimpleGraph.fromEdgeSet_adj] at hAug
          rcases hAug with ⟨⟨x, hxL, _, _, heq⟩, _⟩
          rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hnotB hxL
          · have huR : u ∈ reserved σ' (zeroSet c) := by
              by_contra hnot
              have hrc_u : reservedChoice σ' (zeroSet c) u = u := by simp [reservedChoice, hnot]
              have hvu_eq : v = u := by
                have := Sym2.eq_iff.1 heq
                rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · dsimp only at h1; exact h1
                · dsimp only at h1; rw [h1, hrc_u]
              exact G.ne_of_adj hadjG hvu_eq
            exact huS (Lemma13Helpers.mem_reserved_iff_13 σ' (zeroSet c) u |>.1 huR |>.1)
      have h1_notS : σ v 1 ∉ zeroSet c := (Lemma13Helpers.mem_reserved_iff_13 σ (zeroSet c) v).1 hvR |>.2
      have h1_adj : G.Adj v (σ v 1) :=
        Lemma13Helpers.adj_of_mem_choiceSet_of_adj_13 G ((Lemma13Helpers.mem_outcomes_iff_13 G 2 σ).1 hσ v 1) hadjG
      refine ⟨σ, c, e, he_cross, rfl, ?_, ?_, ?_⟩
      · dsimp only [fN]; rw [dif_pos he_cross, Finset.mem_sigma]
        refine ⟨hσ', Finset.mem_sigma.2 ⟨?_, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨he_br, hnot_aug'⟩, ?_⟩⟩⟩
        · rwa [hpref1]
        · rw [Finset.mem_filter, hbe_eq, hres']
          exact ⟨Finset.mem_univ _, hvR, h1_adj, h1_notS⟩
      · dsimp only [fN]; rw [dif_pos he_cross]; exact hbe_eq
      · dsimp only [fN]; rw [dif_pos he_cross]; exact hpref1
    have hfN_inj : ∀ x₁ ∈ NormAll, ∀ x₂ ∈ NormAll, fN x₁ = fN x₂ → x₁ = x₂ := by
      rintro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨σ₁, c₁, e₁, he1, rfl, _, hbe1, _⟩ := hfN_prop x₁ hx₁
      obtain ⟨σ₂, c₂, e₂, he2, rfl, _, hbe2, _⟩ := hfN_prop x₂ hx₂
      dsimp only [fN] at heq
      rw [dif_pos he1, dif_pos he2] at heq
      have hσ_upd := (Sigma.mk.inj heq).1
      have hrest := eq_of_heq (Sigma.mk.inj heq).2
      have hc_eq : c₁ = c₂ := (Sigma.mk.inj hrest).1
      have hrest2 := eq_of_heq (Sigma.mk.inj hrest).2
      have he_eq : e₁ = e₂ := (Sigma.mk.inj hrest2).1
      have hg_eq : σ₁ (getDesig σ₁ he1).1.1 1 = σ₂ (getDesig σ₂ he2).1.1 1 :=
        eq_of_heq (Sigma.mk.inj hrest2).2
      subst hc_eq he_eq
      have hv_eq : (getDesig σ₁ he1).1.1 = (getDesig σ₂ he2).1.1 := by
        dsimp only [fN] at hbe1 hbe2
        rw [dif_pos he1] at hbe1
        rw [dif_pos he2] at hbe2
        rw [← hbe1, ← hbe2, hσ_upd]
      have hσ_eq : σ₁ = σ₂ := by
        funext a i
        by_cases hav : a = (getDesig σ₁ he1).1.1
        · subst hav
          by_cases hi1 : i = 1
          · subst hi1; rwa [← hv_eq] at hg_eq
          · have := congr_fun (congr_fun hσ_upd (getDesig σ₁ he1).1.1) i
            rwa [Function.update_self, Function.update_of_ne hi1, ← hv_eq,
              Function.update_self, Function.update_of_ne hi1] at this
        · have hav2 : a ≠ (getDesig σ₂ he2).1.1 := hv_eq ▸ hav
          have := congr_fun (congr_fun hσ_upd a) i
          rwa [Function.update_of_ne hav, Function.update_of_ne hav2] at this
      subst hσ_eq; rfl
    calc ∑ x ∈ NormAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ)
        = ∑ x ∈ NormAll, (1 : ℝ) / (numColorings 10 (prefixGraph G (fN x).1 1) : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨_, _, _, _, rfl, _, _, hpref⟩ := hfN_prop x hx
          rw [hpref]
      _ = ∑ y ∈ NormAll.image fN, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
          symm; exact Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hfN_inj x₁ (Finset.mem_coe.1 hx₁) x₂ (Finset.mem_coe.1 hx₂) h)
      _ ≤ ∑ y ∈ TargetAll, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            obtain ⟨_, _, _, _, _, hmem, _, _⟩ := hfN_prop x hx
            exact hmem
          · intro y _ _; positivity
  -- Bound RotAll weight sum by `(81 / 80) * ∑ TargetAll`
  have hRot_le : ∑ x ∈ RotAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) ≤
      (81 / 80 : ℝ) * ∑ y ∈ TargetAll, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
    let fR : (_ : V → Fin 2 → V) × (_ : V → Fin 10) × Sym2 V →
        (_ : V → Fin 2 → V) × (_ : V → Fin 10) × (_ : Sym2 V) × V := fun ⟨σ, c, e⟩ =>
      if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
        let v := (getDesig σ he).1.1
        let u := (getDesig σ he).1.2
        ⟨Function.update σ v (fun i => if i = 0 then σ v 1 else u), ⟨c, ⟨e, σ v 0⟩⟩⟩
      else ⟨σ, ⟨c, ⟨e, e.out.1⟩⟩⟩
    have hfR_prop : ∀ x ∈ RotAll, ∃ (σ : V → Fin 2 → V) (c : V → Fin 10) (e : Sym2 V)
        (he : e ∈ crossingEdges G (prefixGraph G σ 2)),
        x = ⟨σ, c, e⟩ ∧ fR x ∈ TargetAll ∧ bridgeEnd (fR x).1 e = (getDesig σ he).1.1 ∧
        (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ ≤
          (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G (fR x).1 1) : ℝ)⁻¹ := by
      rintro ⟨σ, c, e⟩ hx
      rw [Finset.mem_sigma] at hx
      rcases hx with ⟨hσ, hce⟩
      rw [Finset.mem_sigma, Finset.mem_filter] at hce
      rcases hce with ⟨hc, he_cross, hcond⟩
      rw [dif_pos he_cross] at hcond
      rcases hcond with ⟨hvR, huS, hB, hnotBp⟩
      set v := (getDesig σ he_cross).1.1
      set u := (getDesig σ he_cross).1.2
      have hvu_e : e = s(v, u) := (getDesig σ he_cross).2.1
      have heG : e ∈ G.edgeFinset := (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he_cross |>.1
      have hadjG : G.Adj v u := by
        have h := heG; rw [hvu_e, SimpleGraph.mem_edgeFinset] at h; exact h
      have hsep : ¬ (prefixGraph G σ 2).Reachable v u :=
        (Lemma13Helpers.mem_crossingEdges_iff_13 G _ e).1 he_cross |>.2 v u hvu_e
      let σ' := Function.update σ v (fun i => if i = 0 then σ v 1 else u)
      have hσ' : σ' ∈ outcomes G 2 := by
        rw [Lemma13Helpers.mem_outcomes_iff_13] at hσ ⊢
        intro a i
        by_cases hav : a = v
        · subst hav; dsimp only [σ']; rw [Function.update_self]
          split_ifs
          · exact hσ v 1
          · exact Lemma13Helpers.mem_choiceSet_of_adj_13 G hadjG
        · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
      have hsub_del : (prefixGraph G σ' 2).deleteEdges {e} ≤ prefixGraph G σ 2 := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rcases hab with ⟨⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩, hne_e⟩
        · by_cases hav : a = v
          · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            split_ifs at heq with hi0
            · exact ⟨hadj_ab, Or.inl ⟨1, by simp, heq⟩⟩
            · exfalso; apply hne_e; rw [hvu_e, ← heq]; exact rfl
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq; exact ⟨hadj_ab, Or.inl ⟨i, hi, heq⟩⟩
        · by_cases hbv : b = v
          · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            split_ifs at heq with hi0
            · exact ⟨hadj_ab, Or.inr ⟨1, by simp, heq⟩⟩
            · exfalso; apply hne_e; rw [hvu_e, ← heq, Sym2.eq_swap]; exact rfl
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq; exact ⟨hadj_ab, Or.inr ⟨i, hi, heq⟩⟩
      have he_in_H2 : e ∈ (prefixGraph G σ' 2).edgeFinset := by
        rw [hvu_e, SimpleGraph.mem_edgeFinset]
        exact ⟨hadjG, Or.inl ⟨1, by simp, by dsimp only [σ']; rw [Function.update_self]; simp⟩⟩
      have hcomp_u : ∀ x, (prefixGraph G σ 2).Reachable u x →
          ((prefixGraph G σ' 2).deleteEdges {e}).Reachable u x := by
        intro x hx
        obtain ⟨q⟩ := hx
        have hq : ∀ {a b : V} (q : (prefixGraph G σ 2).Walk a b),
            (prefixGraph G σ 2).Reachable u a → ((prefixGraph G σ' 2).deleteEdges {e}).Reachable a b := by
          intro a b q ha
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q' ih =>
            have hy : (prefixGraph G σ 2).Reachable u y := ha.trans (SimpleGraph.Adj.reachable hxy)
            have hxv : x ≠ v := fun h => hsep (h ▸ ha.symm)
            have hyv : y ≠ v := fun h => hsep (h ▸ hy.symm)
            have hxy' : ((prefixGraph G σ' 2).deleteEdges {e}).Adj x y := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨?_, fun h => ?_⟩
              · rcases hxy with ⟨hadj_xy, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
                · exact ⟨hadj_xy, Or.inl ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hxv]; exact heq⟩⟩
                · exact ⟨hadj_xy, Or.inr ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hyv]; exact heq⟩⟩
              · rw [hvu_e] at h
                rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
            exact (SimpleGraph.Adj.reachable hxy').trans (ih hy)
        exact hq q (SimpleGraph.Reachable.refl _)
      obtain ⟨he_br, hbe_eq⟩ := hbridge_after_switch σ σ' c e he_cross hσ hsub_del he_in_H2 hcomp_u
      have hvS : v ∈ zeroSet c := (Lemma13Helpers.mem_reserved_iff_13 σ (zeroSet c) v).1 hvR |>.1
      have h1_notS : σ v 1 ∉ zeroSet c := (Lemma13Helpers.mem_reserved_iff_13 σ (zeroSet c) v).1 hvR |>.2
      have h0_notS : σ v 0 ∉ zeroSet c := by
        have hc_prop := (Lemma13Helpers.mem_properColorings_iff_13 10 (prefixGraph G σ 1) c).1 hc
        have h0_adj : G.Adj v (σ v 0) :=
          Lemma13Helpers.adj_of_mem_choiceSet_of_adj_13 G ((Lemma13Helpers.mem_outcomes_iff_13 G 2 σ).1 hσ v 0) hadjG
        have hne := hc_prop v (σ v 0) ⟨h0_adj, Or.inl ⟨0, by simp, rfl⟩⟩
        simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvS ⊢
        rw [hvS] at hne
        exact hne.symm
      have hc' : c ∈ properColorings 10 (prefixGraph G σ' 1) := by
        rw [Lemma13Helpers.mem_properColorings_iff_13] at hc ⊢
        intro a b hab
        rcases hab with ⟨hadj_ab, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · have hi0 : i = 0 := by ext; omega
          subst hi0
          by_cases hav : a = v
          · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq; simp at heq
            rw [← heq]; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvS h1_notS
            rw [hvS]; exact fun h => h1_notS h.symm
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
            exact hc a b ⟨hadj_ab, Or.inl ⟨0, by simp, heq⟩⟩
        · have hi0 : i = 0 := by ext; omega
          subst hi0
          by_cases hbv : b = v
          · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq; simp at heq
            rw [← heq]; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvS h1_notS
            rw [hvS]; exact fun h => h1_notS h
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
            exact hc a b ⟨hadj_ab, Or.inr ⟨0, by simp, heq⟩⟩
      have hres' : reserved σ' (zeroSet c) = reserved σ (zeroSet c) := by
        ext x
        rw [Lemma13Helpers.mem_reserved_iff_13, Lemma13Helpers.mem_reserved_iff_13]
        constructor
        · rintro ⟨hxS, hx1⟩; refine ⟨hxS, ?_⟩
          by_cases hxv : x = v
          · subst hxv; exact h1_notS
          · dsimp only [σ'] at hx1; rwa [Function.update_of_ne hxv] at hx1
        · rintro ⟨hxS, hx1⟩; refine ⟨hxS, ?_⟩
          by_cases hxv : x = v
          · subst hxv; dsimp only [σ']; rw [Function.update_self]; simp; exact huS
          · dsimp only [σ']; rw [Function.update_of_ne hxv]; exact hx1
      have hrel' : relDeg G σ' (zeroSet c) = relDeg G σ (zeroSet c) := by
        funext x; unfold relDeg; rw [hres']
      -- Show `v` is not a `B(σ', S)`-leader (so `e ∉ (augBase G σ' S).edgeFinset`)
      have haug_prop := Lemma13Helpers.not_leader_aug_13 G (baseGraph G σ (zeroSet c))
        (reservedChoice σ (zeroSet c)) (relDeg G σ (zeroSet c)) hB hnotBp
      have hrc : reservedChoice σ (zeroSet c) v = σ v 1 := by simp [reservedChoice, hvR]
      rw [hrc] at haug_prop
      have hsep_B : ¬ (baseGraph G σ (zeroSet c)).Reachable v (σ v 1) := by
        intro hr
        have hcl := haug_prop.2
        unfold CompLower at hcl
        rw [Lemma13Helpers.leader_congr_13 _ _ hr] at hcl
        exact lt_irrefl _ hcl
      have hv_not_B' : leader (relDeg G σ' (zeroSet c)) (baseGraph G σ' (zeroSet c)) v ≠ v := by
        intro hL'
        have h1_reach : (baseGraph G σ' (zeroSet c)).Reachable v (σ v 1) := by
          refine SimpleGraph.Adj.reachable ⟨haug_prop.1, Or.inl ⟨0, Or.inl rfl, ?_⟩⟩
          dsimp only [σ']; rw [Function.update_self]; simp
        have hD_reach : (baseGraph G σ' (zeroSet c)).Reachable (σ v 1)
            (leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (σ v 1)) := by
          obtain ⟨q⟩ := Lemma13Helpers.reachable_leader_13 (relDeg G σ (zeroSet c))
            (baseGraph G σ (zeroSet c)) (σ v 1)
          have hq : ∀ {a b : V} (q : (baseGraph G σ (zeroSet c)).Walk a b),
              (baseGraph G σ (zeroSet c)).Reachable (σ v 1) a →
              (baseGraph G σ' (zeroSet c)).Reachable a b := by
            intro a b q ha
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy q' ih =>
              have hy := ha.trans (SimpleGraph.Adj.reachable hxy)
              have hxv : x ≠ v := fun h => hsep_B (h ▸ ha.symm)
              have hyv : y ≠ v := fun h => hsep_B (h ▸ hy.symm)
              have hxy' : (baseGraph G σ' (zeroSet c)).Adj x y := by
                rcases hxy with ⟨hadj_xy, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
                · exact ⟨hadj_xy, Or.inl ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hxv]; exact heq⟩⟩
                · exact ⟨hadj_xy, Or.inr ⟨i, hi, by dsimp only [σ']; rw [Function.update_of_ne hyv]; exact heq⟩⟩
              exact (SimpleGraph.Adj.reachable hxy').trans (ih hy)
          exact hq q (SimpleGraph.Reachable.refl _)
        have hle_rk := Lemma13Helpers.rankKey_le_leader_13 (relDeg G σ' (zeroSet c))
          (baseGraph G σ' (zeroSet c)) (h1_reach.trans hD_reach)
        rw [hL', hrel'] at hle_rk
        have hcl := haug_prop.2
        unfold CompLower at hcl
        dsimp only at hB
        rw [hB] at hcl
        exact not_lt_of_ge hle_rk hcl
      have hnot_aug' : e ∉ (augBase G σ' (zeroSet c)).edgeFinset := by
        rw [hvu_e, SimpleGraph.mem_edgeFinset]
        unfold augBase augment
        intro hmem
        rcases hmem with hB' | hAug
        · rcases hB' with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
          · have hi0 : i = 0 := by rcases hi with h0 | ⟨_, hvS'⟩; { ext; exact h0 }; { exact absurd hvS hvS' }
            subst hi0; dsimp only [σ'] at heq; rw [Function.update_self] at heq; simp at heq
            exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inl ⟨1, by simp, heq⟩⟩)
          · have hσ'_u : σ' u i = σ u i := by
              dsimp only [σ']; rw [Function.update_of_ne (G.ne_of_adj hadjG).symm]
            rw [hσ'_u] at heq
            exact hsep (SimpleGraph.Adj.reachable ⟨hadjG, Or.inr ⟨i, by rcases hi with h0 | ⟨h1, _⟩ <;> omega, heq⟩⟩)
        · rw [SimpleGraph.fromEdgeSet_adj] at hAug
          rcases hAug with ⟨⟨x, hxL, _, _, heq⟩, _⟩
          rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hv_not_B' hxL
          · have huR : u ∈ reserved σ' (zeroSet c) := by
              by_contra hnot
              have hrc_u : reservedChoice σ' (zeroSet c) u = u := by simp [reservedChoice, hnot]
              have hvu_eq : v = u := by
                have := Sym2.eq_iff.1 heq
                rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · dsimp only at h1; exact h1
                · dsimp only at h1; rw [h1, hrc_u]
              exact G.ne_of_adj hadjG hvu_eq
            exact huS (Lemma13Helpers.mem_reserved_iff_13 σ' (zeroSet c) u |>.1 huR |>.1)
      have h0_adj : G.Adj v (σ v 0) :=
        Lemma13Helpers.adj_of_mem_choiceSet_of_adj_13 G ((Lemma13Helpers.mem_outcomes_iff_13 G 2 σ).1 hσ v 0) hadjG
      refine ⟨σ, c, e, he_cross, rfl, ?_, ?_, ?_⟩
      · dsimp only [fR]; rw [dif_pos he_cross, Finset.mem_sigma]
        refine ⟨hσ', Finset.mem_sigma.2 ⟨hc', Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨he_br, hnot_aug'⟩, ?_⟩⟩⟩
        rw [Finset.mem_filter, hbe_eq, hres']
        exact ⟨Finset.mem_univ _, hvR, h0_adj, h0_notS⟩
      · dsimp only [fR]; rw [dif_pos he_cross]; exact hbe_eq
      · dsimp only [fR]; rw [dif_pos he_cross]
        exact Lemma13Helpers.rotation_ratio_le G σ hσ c v u hadjG hvR hB hnotBp
    have hfR_inj : ∀ x₁ ∈ RotAll, ∀ x₂ ∈ RotAll, fR x₁ = fR x₂ → x₁ = x₂ := by
      rintro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨σ₁, c₁, e₁, he1, rfl, _, hbe1, _⟩ := hfR_prop x₁ hx₁
      obtain ⟨σ₂, c₂, e₂, he2, rfl, _, hbe2, _⟩ := hfR_prop x₂ hx₂
      dsimp only [fR] at heq
      rw [dif_pos he1, dif_pos he2] at heq
      have hσ_upd := (Sigma.mk.inj heq).1
      have hrest := eq_of_heq (Sigma.mk.inj heq).2
      have hc_eq : c₁ = c₂ := (Sigma.mk.inj hrest).1
      have hrest2 := eq_of_heq (Sigma.mk.inj hrest).2
      have he_eq : e₁ = e₂ := (Sigma.mk.inj hrest2).1
      have hg_eq : σ₁ (getDesig σ₁ he1).1.1 0 = σ₂ (getDesig σ₂ he2).1.1 0 :=
        eq_of_heq (Sigma.mk.inj hrest2).2
      subst hc_eq he_eq
      have hv_eq : (getDesig σ₁ he1).1.1 = (getDesig σ₂ he2).1.1 := by
        dsimp only [fR] at hbe1 hbe2
        rw [dif_pos he1] at hbe1
        rw [dif_pos he2] at hbe2
        rw [← hbe1, ← hbe2, hσ_upd]
      have hσ_eq : σ₁ = σ₂ := by
        funext a i
        by_cases hav : a = (getDesig σ₁ he1).1.1
        · rw [hav]
          fin_cases i
          · rw [← hv_eq] at hg_eq; exact hg_eq
          · have := congr_fun (congr_fun hσ_upd (getDesig σ₁ he1).1.1) 0
            rw [Function.update_self, ← hv_eq, Function.update_self] at this
            simpa using this
        · have hav2 : a ≠ (getDesig σ₂ he2).1.1 := hv_eq ▸ hav
          have := congr_fun (congr_fun hσ_upd a) i
          rwa [Function.update_of_ne hav, Function.update_of_ne hav2] at this
      subst hσ_eq; rfl
    calc ∑ x ∈ RotAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ)
        ≤ ∑ x ∈ RotAll, (81 / 80 : ℝ) * ((1 : ℝ) / (numColorings 10 (prefixGraph G (fR x).1 1) : ℝ)) := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨_, _, _, _, rfl, _, _, hrat⟩ := hfR_prop x hx
          simpa [one_div] using hrat
      _ = (81 / 80 : ℝ) * ∑ x ∈ RotAll, (1 : ℝ) / (numColorings 10 (prefixGraph G (fR x).1 1) : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (81 / 80 : ℝ) * ∑ y ∈ RotAll.image fR, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
          congr 1; symm; exact Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hfR_inj x₁ (Finset.mem_coe.1 hx₁) x₂ (Finset.mem_coe.1 hx₂) h)
      _ ≤ (81 / 80 : ℝ) * ∑ y ∈ TargetAll, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            obtain ⟨_, _, _, _, _, hmem, _, _⟩ := hfR_prop x hx
            exact hmem
          · intro y _ _; positivity
  -- Step 5: Assemble the final expectation inequality
  have hTarget_sum_le : ∑ y ∈ TargetAll, (1 : ℝ) / (numColorings 10 (prefixGraph G y.1 1) : ℝ) ≤
      ∑ σ' ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ' 1),
          (relPotential G σ' (zeroSet c) (augBase G σ' (zeroSet c)) : ℝ)) /
        (numColorings 10 (prefixGraph G σ' 1) : ℝ) := by
    dsimp only [TargetAll]
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro σ' _
    rw [Finset.sum_sigma, Finset.sum_div]
    apply Finset.sum_le_sum
    intro c _
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hTarget_le σ' c
  have hEta_sum_le : ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((EtaSet σ c).card : ℝ)) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) ≤
      ∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
          (relPotential G σ (zeroSet c) (augBase G σ (zeroSet c)) : ℝ)) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    apply Finset.sum_le_sum
    intro σ _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro c _
    exact_mod_cast heta_le σ c
  have hRot_sum_eq : ∑ x ∈ RotAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) =
      ∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((RotSet σ c).card : ℝ)) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    dsimp only [RotAll]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_sigma, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hNorm_sum_eq : ∑ x ∈ NormAll, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) =
      ∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((NormSet σ c).card : ℝ)) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    dsimp only [NormAll]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_sigma, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsplit_sum : ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        (((crossingEdges G (prefixGraph G σ 2)).filter fun e =>
          if he : e ∈ crossingEdges G (prefixGraph G σ 2) then
            (getDesig σ he).1.1 ∈ reserved σ (zeroSet c) ∧ (getDesig σ he).1.2 ∉ zeroSet c
          else False).card : ℝ)) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) ≤
      (∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((EtaSet σ c).card : ℝ)) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ)) +
      (∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((RotSet σ c).card : ℝ)) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ)) +
      (∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ((NormSet σ c).card : ℝ)) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ)) := by
    simp_rw [← Finset.sum_add_distrib, ← add_div]
    apply Finset.sum_le_sum
    intro σ _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    exact hpart σ c
  have hsum_final : (1 / 14 : ℝ) * ∑ σ ∈ outcomes G 2, (crossingCount G (prefixGraph G σ 2) : ℝ) ≤
      (241 / 80 : ℝ) * ∑ σ ∈ outcomes G 2,
        (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
          (relPotential G σ (zeroSet c) (augBase G σ (zeroSet c)) : ℝ)) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    have hnn : 0 ≤ ∑ σ ∈ outcomes G 2, (crossingCount G (prefixGraph G σ 2) : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have h1 : (1 / 14 : ℝ) * ∑ σ ∈ outcomes G 2, (crossingCount G (prefixGraph G σ 2) : ℝ) ≤
        (3 / 40 : ℝ) * ∑ σ ∈ outcomes G 2, (crossingCount G (prefixGraph G σ 2) : ℝ) := by
      linarith
    linarith [hLHS_le, hsplit_sum, hEta_sum_le, hRot_le, hNorm_le, hTarget_sum_le, hRot_sum_eq, hNorm_sum_eq]
  unfold kOutExpect markedExpect
  rw [mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right hsum_final (Nat.cast_nonneg _)


