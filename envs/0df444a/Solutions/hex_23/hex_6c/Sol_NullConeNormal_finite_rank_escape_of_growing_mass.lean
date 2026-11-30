-- Prove2me | solution 1 for NullConeNormal.finite_rank_escape_of_growing_mass
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:36:43.857893+00:00
-- url     : https://prove2.me/submissions/6e7d1fda-9d97-4417-b5d2-81f81f7a068c

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open Filter InnerProductSpace
open scoped Topology

-- BEGIN SOLUTION HELPERS
private theorem finite_diagonal {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (finite : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    Summable (fun i => inner ℂ (b i) (T (b i))) := by
  classical
  let R := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ R := finite
  let e := stdOrthonormalBasis ℂ R
  have expand (x : H) : T x = ∑ j, inner ℂ (e j : H) (T x) • (e j : H) := by
    let t : R := ⟨T x,x,rfl⟩
    have hx := congrArg R.subtype (e.sum_repr t)
    simpa only [map_sum,map_smul,e.repr_apply_apply,Submodule.subtype_apply,
      Submodule.coe_inner] using hx.symm
  have diag (i : ι) : inner ℂ (b i) (T (b i)) =
      ∑ j, inner ℂ (T.adjoint (e j : H)) (b i) * inner ℂ (b i) (e j : H) := by
    conv_lhs => rw [expand (b i)]
    simp only [inner_sum,inner_smul_right,T.adjoint_inner_left]
  simp_rw [diag]
  exact summable_sum (fun j _ => b.summable_inner_mul_inner (T.adjoint (e j : H)) (e j : H))

theorem solution {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {f : Filter κ} [f.NeBot]
    (cut : κ → Finset ι) (he : Tendsto cut f atTop)
    (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    (hm : Tendsto (fun a => ∑ i ∈ cut a, w i) f atTop) :
    let expectation := fun (a : κ) (T : H →L[ℂ] H) =>
      (∑ i ∈ cut a, w i)⁻¹ • (∑ i ∈ cut a, w i • inner ℂ (b i) (T (b i)))
    (∀ T : H →L[ℂ] H, FiniteDimensional ℂ (LinearMap.range T.toLinearMap) →
      Tendsto (fun a => expectation a T) f (𝓝 0)) ∧
    ¬ ∃ φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      (∀ T, Tendsto (fun a => expectation a T) f (𝓝 (φ T))) ∧
      Tendsto (fun S : Finset ι => φ (∑ i ∈ S, rankOne ℂ (b i) (b i))) atTop (𝓝 1) := by
  intro expectation
  have zero (T : H →L[ℂ] H) (hs : Summable (fun i => inner ℂ (b i) (T (b i)))) :
      Tendsto (fun a => expectation a T) f (𝓝 0) := by
    have hws : Summable (fun i => w i • inner ℂ (b i) (T (b i))) :=
      hs.norm.of_norm_bounded fun i => by
        rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (h0 i)]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1 i)
    have hd := tendsto_inv_atTop_zero.comp hm
    simpa only [expectation, Function.comp_apply, zero_smul] using hd.smul (hws.hasSum.comp he)
  constructor
  · exact fun T hT => zero T (finite_diagonal b T hT)
  · rintro ⟨φ,hφ,hn⟩
    have killed (i : ι) : φ (rankOne ℂ (b i) (b i)) = 0 := by
      apply tendsto_nhds_unique (hφ _)
      apply zero
      simpa only [rankOne_apply,inner_smul_right] using b.summable_inner_mul_inner (b i) (b i)
    have hz : Tendsto (fun S : Finset ι => φ (∑ i ∈ S, rankOne ℂ (b i) (b i))) atTop (𝓝 0) := by
      simpa only [map_sum,killed,Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : Finset ι => (0 : ℂ)) atTop (𝓝 0))
    exact one_ne_zero (tendsto_nhds_unique hn hz)
