-- Prove2me | solution 1 for MetricTSPSublinear.tau_double_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:15.227677+00:00
-- url     : https://prove2.me/submissions/051813a7-fe12-403a-98c5-4e6172e0ffa5

import Theorems.hex_f6.hex_15.Thm_GraphMatching_fracVC_eq

open GraphMatching in
theorem solution {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    (G : SimpleGraph V) (c : V → ι) (hc : ∀ u v, G.Adj u v → c u = c v) :
    GraphMatching.fracVC G = ∑ P, GraphMatching.fracVC (G.comap (fun w : {v // c v = P} => w.1)) ∧
    2 * ∑ P, GraphMatching.fracVC (G.comap (fun w : {v // c v = P} => w.1)) =
      (GraphMatching.matchingNumber (GraphMatching.doubleCover G) : ℝ) := by
  -- basic facts about the feasible-value sets
  have hne : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      ({t | ∃ y, IsFracVC H y ∧ t = ∑ v, y v} : Set ℝ).Nonempty := by
    intro W _ H
    refine ⟨∑ v : W, (1 : ℝ), fun _ => 1, ⟨fun _ => ⟨by norm_num, le_refl _⟩, fun _ _ _ => by norm_num⟩, rfl⟩
  have hbdd : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      BddBelow ({t | ∃ y, IsFracVC H y ∧ t = ∑ v, y v} : Set ℝ) := by
    intro W _ H
    refine ⟨0, ?_⟩
    rintro t ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg (fun v _ => (hy.1 v).1)
  have hfib : ∀ y : V → ℝ, ∑ P, ∑ w : {v // c v = P}, y w.1 = ∑ v, y v :=
    fun y => Fintype.sum_fiberwise c y
  have hge : ∑ P, fracVC (G.comap (fun w : {v // c v = P} => w.1)) ≤ fracVC G := by
    refine le_csInf (hne V G) ?_
    rintro t ⟨y, hy, rfl⟩
    rw [← hfib y]
    refine Finset.sum_le_sum (fun P _ => csInf_le (hbdd _ (G.comap (fun w : {v // c v = P} => w.1))) ⟨fun w => y w.1, ⟨fun w => hy.1 w.1,
      fun a b hab => hy.2 a.1 b.1 hab⟩, rfl⟩)
  have hle : fracVC G ≤ ∑ P, fracVC (G.comap (fun w : {v // c v = P} => w.1)) := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    set k : ℝ := (Fintype.card ι : ℝ) + 1
    have hk : 0 < k := by positivity
    have hex : ∀ P, ∃ Y : {v // c v = P} → ℝ, IsFracVC (G.comap (fun w : {v // c v = P} => w.1)) Y ∧
        ∑ w, Y w < fracVC (G.comap (fun w : {v // c v = P} => w.1)) + ε / k := by
      intro P
      obtain ⟨t, ⟨Y, hY, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (hne _ (G.comap (fun w : {v // c v = P} => w.1)))
        (lt_add_of_pos_right (fracVC (G.comap (fun w : {v // c v = P} => w.1))) (div_pos hε hk))
      exact ⟨Y, hY, ht⟩
    choose Y hY hYv using hex
    have hYc : ∀ v P (hv : c v = P), Y P ⟨v, hv⟩ = Y (c v) ⟨v, rfl⟩ := by
      intro v P hv; subst hv; rfl
    let y : V → ℝ := fun v => Y (c v) ⟨v, rfl⟩
    have hyf : IsFracVC G y := by
      refine ⟨fun v => (hY (c v)).1 ⟨v, rfl⟩, fun u v huv => ?_⟩
      have hcv : c v = c u := (hc u v huv).symm
      have h1 := (hY (c u)).2 ⟨u, rfl⟩ ⟨v, hcv⟩ huv
      simp only [y]
      rw [← hYc v (c u) hcv]
      exact h1
    have hval : ∑ v, y v = ∑ P, ∑ w, Y P w := by
      rw [← hfib y]
      refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun w _ => ?_))
      exact (hYc w.1 P w.2).symm
    calc fracVC G ≤ ∑ v, y v := csInf_le (hbdd V G) ⟨y, hyf, rfl⟩
      _ = ∑ P, ∑ w, Y P w := hval
      _ ≤ ∑ P, (fracVC (G.comap (fun w : {v // c v = P} => w.1)) + ε / k) := Finset.sum_le_sum (fun P _ => (hYv P).le)
      _ = ∑ P, fracVC (G.comap (fun w : {v // c v = P} => w.1)) + (Fintype.card ι : ℝ) * (ε / k) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ∑ P, fracVC (G.comap (fun w : {v // c v = P} => w.1)) + ε := by
          have : (Fintype.card ι : ℝ) * (ε / k) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hk]
            simp only [k]; nlinarith
          linarith
  have heq : fracVC G = ∑ P, fracVC (G.comap (fun w : {v // c v = P} => w.1)) := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact fracVC_eq G
