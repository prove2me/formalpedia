-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P07.perspective_convexity
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T11:03:03.415371+00:00
-- url     : https://prove2.me/submissions/212709b2-ffce-4c6e-a6ea-18640d173599

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

namespace PerspAux

lemma pos_comb {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * x + b * y := by
  have h : 0 < a ∨ 0 < b := by
    by_contra h
    push_neg at h
    linarith [h.1, h.2]
  rcases h with h | h
  · have h1 := mul_pos h hx
    have h2 := mul_nonneg hb hy.le
    linarith
  · have h1 := mul_pos h hy
    have h2 := mul_nonneg ha hx.le
    linarith

lemma key {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {p q p' q' a b : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * q + b * q') * f ((a * p + b * p') / (a * q + b * q')) ≤
      a * (q * f (p / q)) + b * (q' * f (p' / q')) := by
  have hQ := pos_comb hq hq' ha hb hab
  have h := hf.2 (show p / q ∈ Set.Ioi (0 : ℝ) from div_pos hp hq)
    (show p' / q' ∈ Set.Ioi (0 : ℝ) from div_pos hp' hq')
    (div_nonneg (mul_nonneg ha hq.le) hQ.le) (div_nonneg (mul_nonneg hb hq'.le) hQ.le)
    (by rw [← add_div, div_self hQ.ne'])
  simp only [smul_eq_mul] at h
  have e : a * q / (a * q + b * q') * (p / q) + b * q' / (a * q + b * q') * (p' / q') =
      (a * p + b * p') / (a * q + b * q') := by
    field_simp
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hQ.le
  have e2 : (a * q + b * q') * (a * q / (a * q + b * q') * f (p / q) +
      b * q' / (a * q + b * q') * f (p' / q')) = a * (q * f (p / q)) + b * (q' * f (p' / q')) := by
    field_simp
  linarith

lemma key_strict {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) {p q p' q' a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hne : p / q ≠ p' / q') :
    (a * q + b * q') * f ((a * p + b * p') / (a * q + b * q')) <
      a * (q * f (p / q)) + b * (q' * f (p' / q')) := by
  have hQ := pos_comb hq hq' ha.le hb.le hab
  have h := hf.2 (show p / q ∈ Set.Ioi (0 : ℝ) from div_pos hp hq)
    (show p' / q' ∈ Set.Ioi (0 : ℝ) from div_pos hp' hq') hne
    (div_pos (mul_pos ha hq) hQ) (div_pos (mul_pos hb hq') hQ)
    (by rw [← add_div, div_self hQ.ne'])
  simp only [smul_eq_mul] at h
  have e : a * q / (a * q + b * q') * (p / q) + b * q' / (a * q + b * q') * (p' / q') =
      (a * p + b * p') / (a * q + b * q') := by
    field_simp
  rw [e] at h
  have h2 := mul_lt_mul_of_pos_left h hQ
  have e2 : (a * q + b * q') * (a * q / (a * q + b * q') * f (p / q) +
      b * q' / (a * q + b * q') * f (p' / q')) = a * (q * f (p / q)) + b * (q' * f (p' / q')) := by
    field_simp
  linarith

end PerspAux

open QAlgorithms.Papers.Independent.Intakenext100.P07

noncomputable section

open Filter

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology



attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J A B C D X Y Z : Type*}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

variable [Fintype Z] [DecidableEq Z]

theorem solution (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2} (fun x => x.2*f (x.1/x.2)) ∧
    (StrictConvexOn ℝ (Set.Ioi 0) f →
      (∀ q : ℝ, 0 < q → StrictConvexOn ℝ (Set.Ioi 0) (fun p => q*f (p/q))) ∧
      (∀ p : ℝ, 0 < p → StrictConvexOn ℝ (Set.Ioi 0) (fun q => q*f (p/q)))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact ⟨by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact PerspAux.pos_comb hx.1 hy.1 ha hb hab, by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact PerspAux.pos_comb hx.2 hy.2 ha hb hab⟩
  · intro x hx y hy a b ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact PerspAux.key hf hx.1 hx.2 hy.1 hy.2 ha hb hab
  · intro hs
    refine ⟨fun q hq => ⟨convex_Ioi 0, ?_⟩, fun p hp => ⟨convex_Ioi 0, ?_⟩⟩
    · intro x hx y hy hxy a b ha hb hab
      simp only [smul_eq_mul]
      have h := PerspAux.key_strict hs hx hq hy hq ha hb hab
        (fun h => hxy ((div_left_inj' hq.ne').mp h))
      have e : a * q + b * q = q := by rw [← add_mul, hab, one_mul]
      rwa [e] at h
    · intro x hx y hy hxy a b ha hb hab
      simp only [smul_eq_mul]
      have h := PerspAux.key_strict hs hp hx hp hy ha hb hab
        (fun h => hxy (by
          have hx' : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
          have hy' : y ≠ 0 := (show (0 : ℝ) < y from hy).ne'
          field_simp at h
          linarith))
      have e : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
      rwa [e] at h
