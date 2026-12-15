-- Prove2me | solution 1 for BrownSharedSignals.Fluid.lemma_ec4_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:31.413558+00:00
-- url     : https://prove2.me/submissions/bbe15051-ff4d-4c6c-8ff1-c1655b8b75c2

import Definitions.hex_90.hex_86.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

theorem ec44_product {N T : ℕ} (M : Model N T) (p : LocalPolicy M) :
    ∀ (t : ℕ) (h : History M t), ∃ m : (i : Fin N) → Fin (M.stateSize i + 1) → ℝ,
      (∀ i, ∑ b, m i b = 1) ∧
      ∀ s : State M, conditionalState M (independentPolicy M p) t h s = ∏ i, m i (s i) := by
  classical
  intro t
  induction t with
  | zero =>
    intro h
    refine ⟨fun i b => if b = M.initialState i then 1 else 0, ?_, ?_⟩
    · intro i; simp
    · intro s
      simp only [conditionalState]
      by_cases hs : s = M.initialState
      · subst hs; simp
      · rw [if_neg hs]
        have : ∃ i, s i ≠ M.initialState i := by
          by_contra hc; push Not at hc; exact hs (funext hc)
        obtain ⟨i, hi⟩ := this
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ t ih =>
    intro h
    obtain ⟨m, hm1, hm⟩ := ih (Fin.init h)
    set z := current M (Fin.init h)
    refine ⟨fun i y => ∑ x, m i x * ∑ b : Action M t i x z,
        p t (Fin.init h) i x b * ((M.project i).transition t x z b.val) y, ?_, ?_⟩
    · intro i
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
      simp_rw [← Finset.mul_sum]
      have h1 : ∀ x (b : Action M t i x z),
          ∑ y, ((M.project i).transition t x z b.val) y = 1 := fun x b =>
        ((M.project i).transition t x z b.val).p_sum
      simp_rw [h1, mul_one]
      have h2 : ∀ x, ∑ b : Action M t i x z, p t (Fin.init h) i x b = 1 := fun x =>
        (p t (Fin.init h) i x).p_sum
      simp_rw [h2, mul_one]
      exact hm1 i
    · intro s'
      simp only [conditionalState, independentPolicy]
      simp_rw [hm]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [← Finset.prod_mul_distrib]
      rw [Finset.prod_univ_sum]
      rfl

theorem solution {N T : ℕ} (M : Model N T)
    (u : Schedule M) (p : LocalPolicy M) (hp : DynamicFluidPolicy M u p)
    (t : ℕ) (ht : t < T) (h : History M t) (hroot : h 0 = M.initialSignal) :
    ∀ s : State M, conditionalState M (independentPolicy M p) t h s =
      ∏ i, ∑ x : State M,
        if x i = s i then conditionalState M (independentPolicy M p) t h x else 0 := by
  classical
  obtain ⟨m, hm1, hm⟩ := ec44_product M p t h
  intro s
  simp_rw [hm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  -- marginal of a product
  have key : ∀ x : State M, (if x i = s i then ∏ j, m j (x j) else 0) =
      ∏ j, (if j = i → x j = s j then m j (x j) else 0) := by
    intro x
    by_cases hx : x i = s i
    · rw [if_pos hx]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [if_pos]
      intro hj; subst hj; exact hx
    · rw [if_neg hx]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
  simp_rw [key]
  rw [← Fintype.prod_sum (fun j b => if j = i → b = s j then m j b else 0)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, ∑ b, (if j = i → b = s j then m j b else 0) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji, hm1 j]
  rw [this, mul_one]
  simp
