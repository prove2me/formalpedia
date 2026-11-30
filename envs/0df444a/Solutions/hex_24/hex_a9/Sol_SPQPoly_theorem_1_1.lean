-- Prove2me | solution 1 for SPQPoly.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:57:53.500113+00:00
-- url     : https://prove2.me/submissions/ec3c707e-4a09-402e-80bf-7f9823bbc0f5


import Definitions.hex_c5.hex_01.Def_SPQPoly_NPoly
import Definitions.hex_d8.hex_c9.Def_SPQPoly_SigmaPoly
import Definitions.hex_b7.hex_b9.Def_NieYangPareto_nonnegCone
import Definitions.hex_12.hex_5f.Def_SPQPoly_SigmaPolyLe
import Theorems.hex_fb.hex_69.Thm_SemialgebraicSDP_Copositive_Supplement_theorem_3_2
import Theorems.hex_70.hex_4d.Thm_SPQPoly_theorem_3_4

open MvPolynomial SPQPoly SemialgebraicSDP.Copositive.Supplement

private abbrev RPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

private noncomputable def homogenizeTo {n : ℕ} (d : ℕ) (p : RPoly n) : RPoly (n + 1) :=
  ∑ m ∈ p.support, X 0 ^ (d - m.degree) * rename Fin.succ (monomial m (p.coeff m))

private theorem homogeneous_homogenizeTo {n d : ℕ} {p : RPoly n} (hp : p.totalDegree ≤ d) :
    (homogenizeTo d p).IsHomogeneous d := by
  classical
  apply IsHomogeneous.sum
  intro m hm
  have hd : m.degree ≤ d := (le_totalDegree hm).trans hp
  have hh : (monomial m (p.coeff m)).IsHomogeneous m.degree :=
    isHomogeneous_monomial _ rfl
  simpa only [Nat.sub_add_cancel hd] using
    (isHomogeneous_X_pow (R := ℝ) (0 : Fin (n + 1)) (d - m.degree)).mul
      (hh.rename_isHomogeneous (f := Fin.succ))

private theorem eval_homogenizeTo {n d : ℕ} {p : RPoly n} (hp : p.totalDegree ≤ d)
    (x : Fin (n + 1) → ℝ) (hx : x 0 ≠ 0) :
    eval x (homogenizeTo d p) = x 0 ^ d * eval (fun i => x i.succ / x 0) p := by
  classical
  let v (i : Fin n) := x i.succ / x 0
  have hv : x ∘ Fin.succ = fun i => x 0 * v i := by
    funext i
    dsimp [v]
    field_simp [hx]
  conv_rhs => rw [p.as_sum]
  simp only [homogenizeTo, map_sum, Finset.mul_sum, map_mul, map_pow, eval_X, eval_rename]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree ≤ d := (le_totalDegree hm).trans hp
  rw [hv, eval_monomial, eval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hh : x 0 ^ (d - m.degree) * x 0 ^ m.degree = x 0 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  change x 0 ^ (d - m.degree) *
      (p.coeff m * (x 0 ^ m.degree * ∏ i ∈ m.support, v i ^ m i)) =
    x 0 ^ d * (p.coeff m * ∏ i ∈ m.support, v i ^ m i)
  rw [← hh]
  ring

private theorem nonneg_homogenizeTo {n k : ℕ} {p : RPoly n} (hp : p.totalDegree ≤ 2 * k)
    (hpos : ∀ x : Fin n → ℝ, 0 ≤ eval x p) :
    homogenizeTo (2 * k) p ∈ nonnegativeForms (n + 1) (2 * k) := by
  refine ⟨homogeneous_homogenizeTo hp, fun x => ?_⟩
  have away (y : Fin (n + 1) → ℝ) (hy : y 0 ≠ 0) :
      0 ≤ eval y (homogenizeTo (2 * k) p) := by
    rw [eval_homogenizeTo hp y hy, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg (y 0)) _) (hpos _)
  let line (t : ℝ) : Fin (n + 1) → ℝ := Fin.cons t (Fin.tail x)
  have hline : Continuous line := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun t : ℝ => t)
      exact continuous_id
    · change Continuous (fun _ : ℝ => Fin.tail x j)
      exact continuous_const
  let good := {t : ℝ | 0 ≤ eval (line t) (homogenizeTo (2 * k) p)}
  have hc : IsClosed good := isClosed_le continuous_const
    ((MvPolynomial.continuous_eval (homogenizeTo (2 * k) p)).comp hline)
  have hs : ({0}ᶜ : Set ℝ) ⊆ good := by
    intro t ht
    apply away
    simpa [line] using ht
  have hall : Set.univ ⊆ good := by
    rw [← (dense_compl_singleton (0 : ℝ)).closure_eq]
    exact closure_minimal hs hc
  have h := hall (Set.mem_univ (x 0))
  simpa [good, line, Fin.cons_self_tail] using h

private noncomputable def dehom {n : ℕ} : RPoly (n + 1) →ₐ[ℝ] RPoly n :=
  aeval (Fin.cons 1 X)

private theorem dehom_homogenizeTo {n d : ℕ} (p : RPoly n) :
    dehom (homogenizeTo d p) = p := by
  classical
  have h (q : RPoly n) : dehom (rename Fin.succ q) = q := by
    unfold dehom
    rw [aeval_rename]
    have hf : (Fin.cons (1 : RPoly n) X) ∘ Fin.succ = X := by
      funext i
      simp
    rw [hf, aeval_X_left_apply]
  simp only [homogenizeTo, map_sum, map_mul, map_pow, h]
  have hzero : dehom (X (R := ℝ) (0 : Fin (n + 1))) = (1 : RPoly n) := by
    simp [dehom]
  simp only [hzero, one_pow, one_mul]
  exact p.as_sum.symm

private theorem hilbert_positive {n d : ℕ} (hev : Even d)
    (hnd : n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4)) (p : RPoly n)
    (hd : p.totalDegree ≤ d) (hp : ∀ x : Fin n → ℝ, 0 ≤ eval x p) : IsSumSq p := by
  obtain ⟨k, hk⟩ := hev
  have hdk : d = 2 * k := by omega
  have h := (theorem_3_2 (n + 1) k).2.mpr (by omega)
  have hs := nonneg_homogenizeTo (p := p) (k := k) (hdk ▸ hd) hp
  rw [← h] at hs
  obtain ⟨j, v, _, hv⟩ := hs
  have hh := congrArg (dehom (n := n)) hv
  rw [dehom_homogenizeTo] at hh
  simp only [map_sum, map_pow] at hh
  rw [hh]
  exact IsSumSq.sum_sq Finset.univ _

theorem solution (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (hev : Even d) :
    (SigmaPoly n d = NPoly n d ↔ (n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))) ∧
    (SigmaPolyLe n d = NieYangPareto.nonnegCone (Set.univ : Set (Fin n → ℝ)) d ↔
      (n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))) := by
  have hlarge (h : ¬ (n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))) :
      (2 ≤ n ∧ 6 ≤ d) ∨ (3 ≤ n ∧ 4 ≤ d) := by
    obtain ⟨k, hk⟩ := hev
    omega
  have hnonneg (p : RPoly n) (hp : IsSumSq p) (x : Fin n → ℝ) : 0 ≤ eval x p := by
    induction hp with
    | zero => simp
    | sq_add =>
      rw [map_add, map_mul]
      exact add_nonneg (mul_self_nonneg _) (by assumption)
  constructor
  · constructor
    · intro heq
      by_contra h
      obtain ⟨p, hp, hnot⟩ := (theorem_3_4 n d (hlarge h)).1 hev
      change IsSPQ p ∧ p.totalDegree = d ∧ _ at hp
      have hmem : p ∈ NPoly n d := ⟨hp.2.1, hp.2.2⟩
      rw [← heq] at hmem
      exact hnot ⟨hp.1, hmem.1, hmem.2⟩
    · intro h
      ext p
      exact ⟨fun hp => ⟨hp.1, hnonneg p hp.2⟩,
        fun hp => ⟨hp.1, hilbert_positive hev h p hp.1.le hp.2⟩⟩
  · constructor
    · intro heq
      by_contra h
      obtain ⟨p, hp, hnot⟩ := (theorem_3_4 n d (hlarge h)).2
      change IsSPQ p ∧ p.totalDegree ≤ d ∧ _ at hp
      have hmem : p ∈ NieYangPareto.nonnegCone (Set.univ : Set (Fin n → ℝ)) d :=
        ⟨hp.2.1, fun x _ => hp.2.2 x⟩
      rw [← heq] at hmem
      exact hnot ⟨hp.1, hmem.1, hmem.2⟩
    · intro h
      ext p
      exact ⟨fun hp => ⟨hp.1, fun x _ => hnonneg p hp.2 x⟩,
        fun hp => ⟨hp.1, hilbert_positive hev h p hp.1 (fun x => hp.2 x (Set.mem_univ x))⟩⟩

