-- Prove2me | solution 1 for Sarnak.moebius_orthogonal_polynomial_phase_span
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ramanujan
-- created : 2026-11-29T12:50:48.373466+00:00
-- url     : https://prove2.me/submissions/5ee353f5-5731-482e-b093-8d61111ccf6d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_8f.hex_4a.Thm_Sarnak_moebius_orthogonal_polynomial_phase
open scoped BigOperators Topology

open Complex Filter ArithmeticFunction

private lemma moebius_avg_linear
    {ι : Type*} (t : Finset ι) (coeff : ι → ℂ) (seq : ι → ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * ∑ i ∈ t, coeff i * seq i n) / (N : ℂ) =
      ∑ i ∈ t, coeff i *
        ((∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * seq i n) / (N : ℂ)) := by
  calc
    (∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * ∑ i ∈ t, coeff i * seq i n) / (N : ℂ)
      = (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ t, (moebius n : ℂ) * (coeff i * seq i n)) / (N : ℂ) := by
          simp [Finset.mul_sum]
    _ = (∑ i ∈ t, ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * (coeff i * seq i n)) / (N : ℂ) := by
          rw [Finset.sum_comm]
    _ = (∑ i ∈ t, ∑ n ∈ Finset.Icc 1 N, coeff i * ((moebius n : ℂ) * seq i n)) / (N : ℂ) := by
          refine congrArg (fun z => z / (N : ℂ)) ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
          ring
    _ = (∑ i ∈ t, coeff i * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * seq i n) / (N : ℂ) := by
          refine congrArg (fun z => z / (N : ℂ)) ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.mul_sum]
    _ = ∑ i ∈ t, (coeff i * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * seq i n) / (N : ℂ) := by
          simp [Finset.sum_div]
    _ = ∑ i ∈ t, coeff i * ((∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * seq i n) / (N : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

theorem solution (model : ℕ → ℂ)
    (hmodel : model ∈ Submodule.span ℂ (Set.range fun (poly : Polynomial ℝ) (n : ℕ) =>
      Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ))))) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * model n) / (N : ℂ))
      Filter.atTop (𝓝 0) := by
  set S : Set (ℕ → ℂ) :=
    Set.range fun (poly : Polynomial ℝ) (n : ℕ) =>
      Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ)))
  obtain ⟨coeff, t, htS, -, ht⟩ := (Submodule.mem_span_iff_exists_finset_subset).1 hmodel
  have hmodel_eq : model = ∑ a ∈ t, coeff a • a := ht.symm
  have havg :
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * model n) / (N : ℂ)) =
      fun N : ℕ =>
        ∑ a ∈ t, coeff a *
          ((∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * a n) / (N : ℂ)) := by
    funext N
    rw [hmodel_eq]
    have happly : ∀ n : ℕ, (∑ a ∈ t, coeff a • a) n = ∑ a ∈ t, coeff a * a n := by
      intro n
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [happly]
    exact moebius_avg_linear t coeff (fun a => a) N
  rw [havg]
  have hterm :
      ∀ a ∈ t,
        Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * a n) / (N : ℂ))
          atTop (𝓝 0) := by
    intro a ha
    obtain ⟨poly, hpoly⟩ := Set.mem_range.mp (htS ha)
    rw [← hpoly]
    exact Sarnak.moebius_orthogonal_polynomial_phase poly
  have hsum :
      Tendsto (fun N : ℕ =>
        ∑ a ∈ t, coeff a *
          ((∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * a n) / (N : ℂ)))
        atTop (𝓝 (∑ a ∈ t, coeff a * (0 : ℂ))) :=
    tendsto_finsetSum t fun a ha => (hterm a ha).const_mul (coeff a)
  simpa using hsum
