-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P09.threshold_protocol_aborts
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:38:27.343612+00:00
-- url     : https://prove2.me/submissions/5cbbf144-bde5-49da-97db-d86e60ab7165

import Definitions.hex_a7.hex_7c.Def_QAlgorithms_Papers_Independent_Intakethird100_P09
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P09
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Advance50.P47 (Box)
open scoped Matrix ComplexOrder

private lemma prob_bounds {I A B : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] (X : A → Matrix I I ℂ) (Y : B → Matrix I I ℂ)
    (hX : IsPOVM X) (hY : IsPOVM Y) (ρ : Matrix (I × I) (I × I) ℂ)
    (hρ : IsDensityMatrix ρ) (a : A) (b : B) :
    0 ≤ effectProb (Matrix.kronecker (X a) (Y b)) ρ ∧
    effectProb (Matrix.kronecker (X a) (Y b)) ρ ≤ 1 := by
  classical
  let Z := fun i j => Matrix.kronecker (X i) (Y j)
  have hn (i : A) (j : B) : 0 ≤ effectProb (Z i j) ρ := by
    have hz : (Z i j).PosSemidef := (hX.1 i).kronecker (hY.1 j)
    have hp := (hz.hadamard hρ.1.transpose).dotProduct_mulVec_nonneg (fun _ => 1)
    have ht : 0 ≤ ((Z i j) * ρ).trace := by
      simpa [dotProduct,Matrix.mulVec,Matrix.hadamard,Matrix.trace,Matrix.mul_apply] using hp
    exact (Complex.nonneg_iff.mp ht).1
  have hz : ∑ i, ∑ j, Z i j = 1 := by
    calc
      _ = Matrix.kronecker (∑ i, X i) (∑ j, Y j) := by
        ext ⟨u,v⟩ ⟨w,z⟩
        simp only [Matrix.sum_apply,Z,Matrix.kronecker,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by rw [hX.2,hY.2,Matrix.kronecker,Matrix.one_kronecker_one]
  have he : ∑ i, ∑ j, effectProb (Z i j) ρ = 1 := by
    simp only [effectProb,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,hz,
      Matrix.one_mul,hρ.2,Complex.one_re]
  refine ⟨hn a b,?_⟩
  apply le_trans _ he.le
  exact (Finset.single_le_sum (fun j _ => hn a j) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ a))
theorem solution (d : ℕ+) (S : BellScenario) (s : BellCoefficients S)
    (rho : Op (Fin d × Fin d)) (hrho : IsDensityMatrix rho)
    (epsilon0 epsilonV : ℝ) (hv : 0 < epsilonV) (hgap : epsilon0 < epsilonV)
    (hbound : stateValue s rho ≤ classicalBound s + epsilon0)
    (accepts : Box (Fin S.nx) (Fin S.ny) (Fin S.na) (Fin S.nb) → Prop)
    (haccept : ∀ P, accepts P → classicalBound s + epsilonV ≤ bellValue s P) :
    ∀ M : Measurements S (Fin d) (Fin d), ¬ accepts (measuredBox M rho) := by
  -- Only the strict gap is needed once the state bound is given.
  intro M hM
  have hb : BddAbove {v : ℝ | ∃ N : Measurements S (Fin d) (Fin d),
      v = bellValue s (measuredBox N rho)} := by
    refine ⟨∑ x, ∑ y, ∑ a, ∑ b, |s x y a b|,?_⟩
    rintro _ ⟨N,rfl⟩
    unfold bellValue
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    obtain ⟨hp,hq⟩ := prob_bounds (N.alice x) (N.bob y)
      (N.alice_complete x) (N.bob_complete y) rho hrho a b
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hp).trans
      (mul_le_of_le_one_right (abs_nonneg _) hq)
  have hm : bellValue s (measuredBox M rho) ≤ stateValue s rho :=
    le_csSup hb ⟨M,rfl⟩
  exact (not_le_of_gt (add_lt_add_right hgap (classicalBound s)))
    ((haccept _ hM).trans (hm.trans hbound))

end
