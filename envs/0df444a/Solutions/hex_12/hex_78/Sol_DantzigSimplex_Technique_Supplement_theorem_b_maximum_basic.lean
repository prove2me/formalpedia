-- Prove2me | solution 1 for DantzigSimplex.Technique.Supplement.theorem_b_maximum_basic
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:14.648077+00:00
-- url     : https://prove2.me/submissions/cce57e79-d62f-45f8-be92-719a4d361a78

import Mathlib
import Definitions.hex_b2.hex_22.Def_DantzigSimplex_Technique_Problem

open DantzigSimplex
open DantzigSimplex.Technique

open DantzigSimplex.Technique

theorem solution {m n : ℕ} (p : Problem m n)
    (hfeas : ∃ w : Fin n → ℝ, p.Feasible w)
    (hbdd : ∃ U : ℝ, ∀ w : Fin n → ℝ, p.Feasible w → p.objective w ≤ U) :
    ∃ w : Fin n → ℝ, p.MaximumFeasible w ∧
      (Finset.univ.filter (fun j => 0 < w j)).card ≤ m ∧
      (n : ℤ) - (m : ℤ) ≤ ((Finset.univ.filter (fun j => w j = 0)).card : ℤ) := by
        classical
        obtain ⟨w0, hw0⟩ := hfeas
        obtain ⟨U, hU⟩ := hbdd
        -- linearity facts
        have hcomb_lin : ∀ (w e : Fin n → ℝ) (t : ℝ),
            p.combine (fun j => w j + t * e j) = fun a => p.combine w a + t * p.combine e a := by
          intro w e t
          funext a
          simp only [Problem.combine, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hobj_lin : ∀ (w e : Fin n → ℝ) (t : ℝ),
            p.objective (fun j => w j + t * e j) = p.objective w + t * p.objective e := by
          intro w e t
          simp only [Problem.objective, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hcomb_neg : ∀ e : Fin n → ℝ, p.combine (fun j => -e j) = fun a => - p.combine e a := by
          intro e; funext a
          simp only [Problem.combine, neg_mul, Finset.sum_neg_distrib]
        have hobj_neg : ∀ e : Fin n → ℝ, p.objective (fun j => -e j) = - p.objective e := by
          intro e
          simp only [Problem.objective, neg_mul, Finset.sum_neg_distrib]
        -- no improving ray
        have hray : ∀ e : Fin n → ℝ, p.combine e = 0 → (∀ j, 0 ≤ e j) → p.objective e ≤ 0 := by
          intro e he hnn
          by_contra hpos
          push Not at hpos
          set s : ℝ := (|U - p.objective w0| + 1) / p.objective e with hs
          have hs0 : 0 ≤ s := div_nonneg (by positivity) hpos.le
          have hfv : p.Feasible (fun j => w0 j + s * e j) := by
            refine ⟨fun j => add_nonneg (hw0.1 j) (mul_nonneg hs0 (hnn j)), ?_⟩
            rw [hcomb_lin, hw0.2, he]
            funext a; simp
          have := hU _ hfv
          rw [hobj_lin] at this
          have h2 : s * p.objective e = |U - p.objective w0| + 1 := by
            rw [hs]; field_simp
          rw [h2] at this
          have := le_abs_self (U - p.objective w0)
          linarith
        -- basic predicate
        let Basic : (Fin n → ℝ) → Prop := fun w =>
          ∀ d : Fin n → ℝ, (∀ j, w j = 0 → d j = 0) → p.combine d = 0 → d = 0
        -- reduction
        have hred : ∀ k : ℕ, ∀ w : Fin n → ℝ, p.Feasible w →
            (Finset.univ.filter (fun j => w j ≠ 0)).card = k →
            ∃ v, p.Feasible v ∧ Basic v ∧ p.objective w ≤ p.objective v := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
          intro w hw hk
          by_cases hB : Basic w
          · exact ⟨w, hw, hB, le_rfl⟩
          simp only [Basic, not_forall] at hB
          obtain ⟨d, hdsupp, hdc, hd0⟩ := hB
          -- find a good direction e
          have hgood : ∃ e : Fin n → ℝ, (∀ j, w j = 0 → e j = 0) ∧ p.combine e = 0 ∧
              0 ≤ p.objective e ∧ ∃ j, e j < 0 := by
            have hndc : p.combine (fun j => -d j) = 0 := by
              rw [hcomb_neg, hdc]; funext a; simp
            have hndsupp : ∀ j, w j = 0 → (fun j => -d j) j = 0 := by
              intro j hj; simp [hdsupp j hj]
            by_cases h1 : 0 ≤ p.objective d
            · by_cases h2 : ∃ j, d j < 0
              · exact ⟨d, hdsupp, hdc, h1, h2⟩
              · push Not at h2
                have h3 := hray d hdc h2
                obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
                  by_contra hc; push Not at hc; exact hd0 (funext hc)
                refine ⟨fun j => -d j, hndsupp, hndc, by rw [hobj_neg]; linarith, j, ?_⟩
                have := lt_of_le_of_ne (h2 j) (Ne.symm hj)
                simp only; linarith
            · push Not at h1
              refine ⟨fun j => -d j, hndsupp, hndc, by rw [hobj_neg]; linarith, ?_⟩
              by_contra h2
              push Not at h2
              have := hray _ hndc h2
              rw [hobj_neg] at this
              linarith
          obtain ⟨e, hesupp, hec, heobj, hneg⟩ := hgood
          obtain ⟨j0, hj0T, hj0min⟩ := Finset.exists_min_image
            (Finset.univ.filter (fun j => e j < 0)) (fun j => w j / (-e j))
            (by obtain ⟨j, hj⟩ := hneg; exact ⟨j, by simp [hj]⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0T hj0min
          set t : ℝ := w j0 / (-e j0) with ht
          have ht0 : 0 ≤ t := div_nonneg (hw.1 j0) (by linarith)
          set v : Fin n → ℝ := fun j => w j + t * e j with hv
          have hvnn : ∀ j, 0 ≤ v j := by
            intro j
            simp only [hv]
            by_cases hej : e j < 0
            · have := hj0min j hej
              rw [le_div_iff₀ (by linarith)] at this
              linarith
            · push Not at hej
              have := mul_nonneg ht0 hej
              linarith [hw.1 j]
          have hvfeas : p.Feasible v := by
            refine ⟨hvnn, ?_⟩
            rw [hv, hcomb_lin, hw.2, hec]
            funext a; simp
          have hvobj : p.objective w ≤ p.objective v := by
            rw [hv, hobj_lin]
            have := mul_nonneg ht0 heobj
            linarith
          have hvj0 : v j0 = 0 := by
            simp only [hv, ht]
            have : e j0 ≠ 0 := ne_of_lt hj0T
            field_simp
            ring
          have hwj0 : w j0 ≠ 0 := by
            intro h; have := hesupp j0 h; linarith
          have hsub : Finset.univ.filter (fun j => v j ≠ 0) ⊂ Finset.univ.filter (fun j => w j ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨j0, by simp [hwj0], by simp [hvj0]⟩
            · intro j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro hvj hwj
              apply hvj
              simp only [hv, hwj, hesupp j hwj]; ring
          have hlt := Finset.card_lt_card hsub
          obtain ⟨u, hu1, hu2, hu3⟩ := ih _ (hk ▸ hlt) v hvfeas rfl
          exact ⟨u, hu1, hu2, le_trans hvobj hu3⟩
        -- finiteness of basic feasible set
        let B : Set (Fin n → ℝ) := {v | p.Feasible v ∧ Basic v}
        have hBfin : B.Finite := by
          apply Set.Finite.of_finite_image (f := fun v => Finset.univ.filter (fun j => v j = 0))
          · exact Set.toFinite _
          · intro v hv v' hv' hvv'
            have hiff : ∀ j, v j = 0 ↔ v' j = 0 := by
              intro j
              have := congrArg (fun s => j ∈ s) hvv'
              simpa using this
            have hd := hv.2 (fun j => v j - v' j) (by
                intro j hj; simp [hj, (hiff j).mp hj]) (by
                funext a
                have h1 := congrFun hv.1.2 a
                have h2 := congrFun hv'.1.2 a
                simp only [Problem.combine] at h1 h2 ⊢
                simp only [sub_mul, Finset.sum_sub_distrib, h1, h2]; simp)
            funext j
            have := congrFun hd j
            simp at this
            linarith
        have hBne : B.Nonempty := by
          obtain ⟨v, hv1, hv2, -⟩ := hred _ w0 hw0 rfl
          exact ⟨v, hv1, hv2⟩
        obtain ⟨a, ⟨haF, haB⟩, hamax⟩ := Set.exists_max_image B p.objective hBfin hBne
        have hopt : p.MaximumFeasible a := by
          refine ⟨haF, fun u hu => ?_⟩
          obtain ⟨b, hb1, hb2, hb3⟩ := hred _ u hu rfl
          exact le_trans hb3 (hamax b ⟨hb1, hb2⟩)
        have hcard : (Finset.univ.filter (fun j => 0 < a j)).card ≤ m := by
          have hli : LinearIndependent ℝ (fun i : {j // 0 < a j} => p.col i.1) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            let d : Fin n → ℝ := fun j => if h : 0 < a j then g ⟨j, h⟩ else 0
            have hd := haB d (by
                intro j hj
                simp [d, hj]) (by
                funext x
                simp only [Problem.combine]
                rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < a j)]
                have h1 : ∑ i : {j // 0 < a j}, d i * p.col i x = ∑ i : {j // 0 < a j}, g i * p.col i x := by
                  apply Finset.sum_congr rfl
                  intro i _
                  simp [d, i.2]
                have h2 : ∑ i : {j // ¬ 0 < a j}, d i * p.col i x = 0 := by
                  apply Finset.sum_eq_zero
                  intro i _
                  simp [d, i.2]
                rw [h1, h2]
                have := congrFun hg x
                simpa [Finset.sum_apply] using this)
            intro i
            have := congrFun hd i.1
            simpa [d, i.2] using this
          have := hli.fintype_card_le_finrank
          rw [Module.finrank_fin_fun, Fintype.card_subtype] at this
          exact this
        refine ⟨a, hopt, hcard, ?_⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < a j)
        have heq : Finset.univ.filter (fun j => ¬ 0 < a j) = Finset.univ.filter (fun j => a j = 0) := by
          apply Finset.filter_congr
          intro j _
          constructor
          · intro h; exact le_antisymm (not_lt.mp h) (haF.1 j)
          · intro h; simp [h]
        rw [heq, Finset.card_univ, Fintype.card_fin] at hsplit
        omega
