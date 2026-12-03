-- Prove2me | solution 1 for StatComplexityDM.LowerBound.multiplicative_hellinger
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T18:43:05.74278+00:00
-- url     : https://prove2.me/submissions/a5510cad-ff57-4fa4-ac69-d61773362e4a

import Mathlib
import Definitions.hex_4c.hex_2d.Def_StatComplexityDM_LowerBound_Core
import Definitions.hex_51.hex_ea.Def_FoundationsRL_GeneralDM_Divergences

private theorem expectation_bound_of_square_root (x y c : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : |x-y| ≤ Real.sqrt (2*c*(x+y))) :
    x ≤ 3*y+4*c := by
  by_contra! hn
  let z := x-(3*y+4*c)
  have hz : 0 < z := sub_pos.mpr hn
  have hxy : 0 ≤ x-y := by linarith
  have harg : 0 ≤ 2*c*(x+y) := by positivity
  have hsmall : (x-y)^2 ≤ 2*c*(x+y) := by
    have hh : x-y ≤ Real.sqrt (2*c*(x+y)) := by simpa [abs_of_nonneg hxy] using h
    have hsq := (sq_le_sq₀ hxy (Real.sqrt_nonneg _)).2 hh
    rwa [Real.sq_sqrt harg] at hsq
  have heq : x = z+3*y+4*c := by dsimp [z]; ring
  rw [heq] at hsmall
  have hpos : 0 < 4*y^2+8*c*y+8*c^2+4*y*z+6*c*z+z^2 := by positivity
  nlinarith only [hsmall, hpos]

private theorem finite_pinsker_core {Ω : Type*} [Fintype Ω]
    (P Q h : Ω → ℝ) (R : ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hR : 0 ≤ R) (hh : ∀ x, P x ≠ 0 ∨ Q x ≠ 0 → 0 ≤ h x ∧ h x ≤ R) :
    let x := ∑ a, P a * h a
    let y := ∑ a, Q a * h a
    let d := ∑ a, (Real.sqrt (P a) - Real.sqrt (Q a)) ^ 2
    |x-y| ≤ Real.sqrt (2*R*(x+y)*d) ∧ x ≤ 3*y+4*R*d := by
  classical
  dsimp only
  let x := ∑ a, P a * h a
  let y := ∑ a, Q a * h a
  let d := ∑ a, (Real.sqrt (P a) - Real.sqrt (Q a)) ^ 2
  change |x-y| ≤ Real.sqrt (2*R*(x+y)*d) ∧ x ≤ 3*y+4*R*d
  let f := fun a => Real.sqrt (P a) - Real.sqrt (Q a)
  let g := fun a => h a * (Real.sqrt (P a) + Real.sqrt (Q a))
  have hx : 0 ≤ x := Finset.sum_nonneg fun a _ => by
    by_cases ha : P a = 0
    · simp [ha]
    · exact mul_nonneg (hP a) (hh a (Or.inl ha)).1
  have hy : 0 ≤ y := Finset.sum_nonneg fun a _ => by
    by_cases ha : Q a = 0
    · simp [ha]
    · exact mul_nonneg (hQ a) (hh a (Or.inr ha)).1
  have hd : 0 ≤ d := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hfg : (∑ a, f a*g a) = x-y := by
    dsimp [x,y]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [f,g]
    calc
      _ = (Real.sqrt (P a)^2-Real.sqrt (Q a)^2)*h a := by ring
      _ = _ := by rw [Real.sq_sqrt (hP a), Real.sq_sqrt (hQ a)]; ring
  have hg : (∑ a, (g a)^2) ≤ 2*R*(x+y) := by
    calc
      _ ≤ ∑ a, (2*R)*(P a*h a+Q a*h a) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : P a ≠ 0 ∨ Q a ≠ 0
        · have hb := hh a ha
          let u := Real.sqrt (P a)
          let v := Real.sqrt (Q a)
          have hu : u^2 = P a := Real.sq_sqrt (hP a)
          have hv : v^2 = Q a := Real.sq_sqrt (hQ a)
          change (h a*(u+v))^2 ≤ (2*R)*(P a*h a+Q a*h a)
          rw [← hu, ← hv]
          calc
            _ = (h a)^2*(u+v)^2 := by ring
            _ ≤ (R*h a)*(u+v)^2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right hb.2 hb.1
            _ ≤ (R*h a)*(2*(u^2+v^2)) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u-v)]) (mul_nonneg hR hb.1)
            _ = _ := by ring
        · push Not at ha
          simp [g, ha.1, ha.2]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hfg] at hcs
  have hab : |x-y| ≤ Real.sqrt (2*R*(x+y)*d) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    calc
      _ ≤ d*∑ a, (g a)^2 := hcs
      _ ≤ d*(2*R*(x+y)) := mul_le_mul_of_nonneg_left hg hd
      _ = _ := by ring
  refine ⟨hab, ?_⟩
  have he : 2*R*(x+y)*d = 2*(R*d)*(x+y) := by ring
  rw [he] at hab
  calc
    _ ≤ 3*y+4*(R*d) := expectation_bound_of_square_root x y (R*d) hx hy (mul_nonneg hR hd) hab
    _ = _ := by ring
open StatComplexityDM.LowerBound FoundationsRL.GeneralDM

theorem solution {Ω : Type*} [Fintype Ω]
    (P Q : Ω → ℝ) (hP : IsDist P) (hQ : IsDist Q) (h : Ω → ℝ) (R : ℝ)
    (hRangeP : ∀ ω, P ω ≠ 0 → 0 ≤ h ω ∧ h ω ≤ R)
    (hRangeQ : ∀ ω, Q ω ≠ 0 → 0 ≤ h ω ∧ h ω ≤ R) :
    |(∑ ω, P ω * h ω) - (∑ ω, Q ω * h ω)| ≤
        Real.sqrt (2 * R * ((∑ ω, P ω * h ω) + (∑ ω, Q ω * h ω)) *
          hellingerSq P Q) ∧
      (∑ ω, P ω * h ω) ≤ 3 * (∑ ω, Q ω * h ω) +
        4 * R * hellingerSq P Q := by
  have hp : ∃ a, P a ≠ 0 := by
    by_contra! hz
    simpa [hz] using hP.2
  obtain ⟨a, ha⟩ := hp
  have hR := (hRangeP a ha).1.trans (hRangeP a ha).2
  exact finite_pinsker_core P Q h R hP.1 hQ.1 hR fun a ha =>
    ha.elim (hRangeP a) (hRangeQ a)
#print axioms solution
