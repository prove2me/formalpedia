-- Prove2me | solution 1 for QuadBogolyubov.lemma_D_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:35:33.00271+00:00
-- url     : https://prove2.me/submissions/9668345f-8a45-4420-9d9a-c59cb8de68c5

import Mathlib
import Definitions.hex_c3.hex_8c.Def_QuadBogolyubov_IsRooted
import Definitions.hex_3b.hex_6d.Def_QuadBogolyubov_gowersU3

set_option autoImplicit false

open scoped BigOperators Pointwise

open QuadBogolyubov

theorem qb_finsupp_split {n : ℕ} (s : Fin n →₀ ℕ) (hs : s ≠ 0) :
    ∃ (i : Fin n) (s' : Fin n →₀ ℕ), s = s' + Finsupp.single i 1 ∧
      (s.sum fun _ e => e) = (s'.sum fun _ e => e) + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Finsupp.ext h)
  refine ⟨i, s - Finsupp.single i 1, (Finsupp.sub_add_single_one_cancel hi).symm, ?_⟩
  conv_lhs => rw [← Finsupp.sub_add_single_one_cancel hi]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

theorem qb_finsupp_class {n : ℕ} (s : Fin n →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ 2) :
    s = 0 ∨ (∃ i, s = Finsupp.single i 1) ∨ ∃ i j, s = Finsupp.single i 1 + Finsupp.single j 1 := by
  by_cases h0 : s = 0
  · exact Or.inl h0
  obtain ⟨i, s1, e1, d1⟩ := qb_finsupp_split s h0
  by_cases h1 : s1 = 0
  · right; left; exact ⟨i, by rw [e1, h1, zero_add]⟩
  obtain ⟨j, s2, e2, d2⟩ := qb_finsupp_split s1 h1
  have : s2 = 0 := by
    by_contra h2
    obtain ⟨k, s3, e3, d3⟩ := qb_finsupp_split s2 h2
    omega
  right; right
  exact ⟨j, i, by rw [e1, e2, this, zero_add]⟩

theorem qb_cube_arith : ∀ xi xj ai aj bi bj ci cj : ZMod 2,
    (xi + ai + bi + ci) * (xj + aj + bj + cj) =
      (xi + ai + bi) * (xj + aj + bj) + (xi + ai + ci) * (xj + aj + cj) +
      (xi + bi + ci) * (xj + bj + cj) + (xi + ai) * (xj + aj) + (xi + bi) * (xj + bj) +
      (xi + ci) * (xj + cj) + xi * xj := by decide

theorem qb_cube_arith1 : ∀ xi ai bi ci : ZMod 2,
    (xi + ai + bi + ci) =
      (xi + ai + bi) + (xi + ai + ci) + (xi + bi + ci) + (xi + ai) + (xi + bi) + (xi + ci) + xi := by
  decide

/-- third derivative of a quadratic polynomial vanishes -/
theorem qb_cube {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (x a b c : Fin n → ZMod 2) :
    q (x + a + b + c) = q (x + a + b) + q (x + a + c) + q (x + b + c) + q (x + a) + q (x + b)
      + q (x + c) + q x := by
  obtain ⟨p, hp, hqp⟩ := hq
  simp only [hqp]
  have hev : ∀ y : Fin n → ZMod 2, MvPolynomial.eval y p
      = ∑ s ∈ p.support, MvPolynomial.eval y (MvPolynomial.monomial s (p.coeff s)) := by
    intro y
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  simp only [hev, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : (s.sum fun _ e => e) ≤ 2 := le_trans (MvPolynomial.le_totalDegree hs) hp
  simp only [MvPolynomial.eval_monomial]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases qb_finsupp_class s hdeg with h | ⟨i, h⟩ | ⟨i, j, h⟩
  · subst h; simp
    generalize MvPolynomial.coeff 0 p = t
    revert t; decide
  · subst h
    have hprod : ∀ y : Fin n → ZMod 2,
        (Finsupp.single i 1).prod (fun n e => y n ^ e) = y i := by
      intro y; rw [Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _), pow_one]
    simp only [hprod, Pi.add_apply]
    rw [qb_cube_arith1 (x i) (a i) (b i) (c i)]; ring
  · subst h
    have hprod : ∀ y : Fin n → ZMod 2,
        (Finsupp.single i 1 + Finsupp.single j 1).prod (fun n e => y n ^ e) = y i * y j := by
      intro y
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _),
        Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _), pow_one, pow_one]
    simp only [hprod, Pi.add_apply]
    rw [qb_cube_arith (x i) (x j) (a i) (a j) (b i) (b j) (c i) (c j)]; ring

theorem solution {n : ℕ} (W : QuadVariety n) (hW : IsRooted W) :
    (∀ x₁ x₂ x₃ : Fin n → ZMod 2,
      (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          x₁ + x₂ ∈ W.carrier ∧ x₁ + x₃ ∈ W.carrier ∧ x₂ + x₃ ∈ W.carrier) ↔
        (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          (x₁, x₂) ∈ bilinVar W ∧ (x₁, x₃) ∈ bilinVar W ∧ (x₂, x₃) ∈ bilinVar W)) ∧
    (∀ x₁ x₂ x₃ : Fin n → ZMod 2,
      ∏ ε ∈ Finset.univ.filter (fun ε : Fin 3 → ZMod 2 => ε ≠ 0),
          (ind W.carrier (ε 0 • x₁ + ε 1 • x₂ + ε 2 • x₃) : ℝ) =
        ((ind W.carrier x₁ : ℝ) * ind W.carrier x₂ * ind W.carrier x₃) *
          ((ind (bilinVar W) (x₁, x₂) : ℝ) * ind (bilinVar W) (x₁, x₃) *
            ind (bilinVar W) (x₂, x₃))) ∧
    (∀ x y z : Fin 2 → (Fin n → ZMod 2),
      (∀ i, x i ∈ W.carrier) → (∀ j, y j ∈ W.carrier) → (∀ k, z k ∈ W.carrier) →
      (∀ i j, (x i, y j) ∈ bilinVar W) → (∀ i k, (x i, z k) ∈ bilinVar W) →
      (∀ j k, (y j, z k) ∈ bilinVar W) →
      ∀ i j k, x i + y j + z k ∈ W.carrier) := by
  classical
  obtain ⟨hd1, hb0, hq0⟩ := hW
  haveI : IsEmpty (Fin W.d1) := by rw [hd1]; infer_instance
  have hc : ∀ x, x ∈ W.carrier ↔ ∀ j, W.q j x = 0 := by
    intro x
    simp [QuadVariety.carrier, hb0]
  have hb : ∀ x y, (x, y) ∈ bilinVar W ↔ ∀ j, W.q j (x + y) + W.q j x + W.q j y = 0 := by
    intro x y
    simp [bilinVar, bilin, hq0]
  have hP : ∀ u v, u ∈ W.carrier → v ∈ W.carrier → ((u, v) ∈ bilinVar W ↔ u + v ∈ W.carrier) := by
    intro u v hu hv
    rw [hb, hc]
    constructor
    · intro h j
      have := h j
      rw [(hc u).1 hu j, (hc v).1 hv j] at this
      simpa using this
    · intro h j
      rw [(hc u).1 hu j, (hc v).1 hv j, h j]; simp
  have hT : ∀ u v w, u ∈ W.carrier → v ∈ W.carrier → w ∈ W.carrier → (u, v) ∈ bilinVar W →
      (u, w) ∈ bilinVar W → (v, w) ∈ bilinVar W → u + v + w ∈ W.carrier := by
    intro u v w hu hv hw huv huw hvw
    have h1 := (hP u v hu hv).1 huv
    have h2 := (hP u w hu hw).1 huw
    have h3 := (hP v w hv hw).1 hvw
    rw [hc] at *
    intro j
    have := qb_cube (W.q j) (W.q_quad j) 0 u v w
    simp only [zero_add] at this
    rw [this, h1 j, h2 j, h3 j, hu j, hv j, hw j, hq0 j]; simp
  have hA : ∀ x₁ x₂ x₃ : Fin n → ZMod 2,
      (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          x₁ + x₂ ∈ W.carrier ∧ x₁ + x₃ ∈ W.carrier ∧ x₂ + x₃ ∈ W.carrier) ↔
        (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          (x₁, x₂) ∈ bilinVar W ∧ (x₁, x₃) ∈ bilinVar W ∧ (x₂, x₃) ∈ bilinVar W) := by
    intro x₁ x₂ x₃
    constructor
    · rintro ⟨h1, h2, h3, h12, h13, h23⟩
      exact ⟨h1, h2, h3, (hP _ _ h1 h2).2 h12, (hP _ _ h1 h3).2 h13, (hP _ _ h2 h3).2 h23⟩
    · rintro ⟨h1, h2, h3, h12, h13, h23⟩
      exact ⟨h1, h2, h3, (hP _ _ h1 h2).1 h12, (hP _ _ h1 h3).1 h13, (hP _ _ h2 h3).1 h23⟩
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hindR : ∀ (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2),
      (ind S x : ℝ) = if x ∈ S then 1 else 0 := by
    intro S x; unfold ind; split_ifs <;> rfl
  have hindB : ∀ (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
      (ind S x : ℝ) = if x ∈ S then 1 else 0 := by
    intro S x; unfold ind; split_ifs <;> rfl
  refine ⟨hA, ?_, ?_⟩
  · intro x₁ x₂ x₃
    by_cases H : (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          (x₁, x₂) ∈ bilinVar W ∧ (x₁, x₃) ∈ bilinVar W ∧ (x₂, x₃) ∈ bilinVar W)
    · have H' := (hA x₁ x₂ x₃).2 H
      obtain ⟨m1, m2, m3, b12, b13, b23⟩ := H
      obtain ⟨_, _, _, m12, m13, m23⟩ := H'
      have m123 := hT _ _ _ m1 m2 m3 b12 b13 b23
      have rhs : ((ind W.carrier x₁ : ℝ) * ind W.carrier x₂ * ind W.carrier x₃) *
          ((ind (bilinVar W) (x₁, x₂) : ℝ) * ind (bilinVar W) (x₁, x₃) *
            ind (bilinVar W) (x₂, x₃)) = 1 := by
        rw [hindR, hindR, hindR, hindB, hindB, hindB, if_pos m1, if_pos m2, if_pos m3, if_pos b12,
          if_pos b13, if_pos b23]; norm_num
      rw [rhs]
      apply Finset.prod_eq_one
      intro ε hε
      have hε0 : ε ≠ 0 := (Finset.mem_filter.1 hε).2
      have hmem : ε 0 • x₁ + ε 1 • x₂ + ε 2 • x₃ ∈ W.carrier := by
        rcases hz (ε 0) with h0 | h0 <;> rcases hz (ε 1) with h1 | h1 <;>
          rcases hz (ε 2) with h2 | h2 <;> rw [h0, h1, h2] <;>
          simp only [zero_smul, one_smul, zero_add, add_zero]
        · exfalso; apply hε0; funext i; fin_cases i <;> simpa
        all_goals assumption
      rw [hindR, if_pos hmem]
    · have rhs : ((ind W.carrier x₁ : ℝ) * ind W.carrier x₂ * ind W.carrier x₃) *
          ((ind (bilinVar W) (x₁, x₂) : ℝ) * ind (bilinVar W) (x₁, x₃) *
            ind (bilinVar W) (x₂, x₃)) = 0 := by
        rw [hindR, hindR, hindR, hindB, hindB, hindB]
        split_ifs <;> first | (exfalso; exact H ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩) | simp
      rw [rhs]
      by_contra hne
      have hne := Finset.prod_ne_zero_iff.1 hne
      have hm : ∀ ε : Fin 3 → ZMod 2, ε ≠ 0 → ε 0 • x₁ + ε 1 • x₂ + ε 2 • x₃ ∈ W.carrier := by
        intro ε hε
        have := hne ε (Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩)
        rw [hindR] at this
        by_contra hc'
        exact this (if_neg hc')
      apply H
      apply (hA x₁ x₂ x₃).1
      have e1 := hm ![1, 0, 0] (by decide)
      have e2 := hm ![0, 1, 0] (by decide)
      have e3 := hm ![0, 0, 1] (by decide)
      have e12 := hm ![1, 1, 0] (by decide)
      have e13 := hm ![1, 0, 1] (by decide)
      have e23 := hm ![0, 1, 1] (by decide)
      simp at e1 e2 e3 e12 e13 e23
      exact ⟨e1, e2, e3, e12, e13, e23⟩
  · intro x y z hx hy hz' hxy hxz hyz i j k
    exact hT _ _ _ (hx i) (hy j) (hz' k) (hxy i j) (hxz i k) (hyz j k)
