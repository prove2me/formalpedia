-- Prove2me | solution 1 for PolyakJuditsky.Averaging.tendstoInDistribution_multivariateGaussian_of_inner
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:18:40.224274+00:00
-- url     : https://prove2.me/submissions/6cacd952-ff40-470a-af37-c53b91b2b626

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology Complex
namespace PJ_F6
theorem charFun_map_inner {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin N)) (hY : AEMeasurable Y P) (u : EuclideanSpace ℝ (Fin N)) :
    charFun (P.map Y) u = charFun (P.map (fun ω => inner ℝ u (Y ω))) 1 := by
  have hY' : AEMeasurable (fun ω => inner ℝ u (Y ω)) P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hY
  rw [charFun_apply, charFun_apply_real, integral_map hY (by fun_prop),
    integral_map hY' (by fun_prop)]
  congr 1; funext ω
  rw [real_inner_comm]
  simp
end PJ_F6
open PJ_F6 in
theorem solution {N : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Cov : Matrix (Fin N) (Fin N) ℝ)
    (hCov : Cov.PosSemidef) (hY : ∀ n, AEMeasurable (Y n) P)
    (h : ∀ u : EuclideanSpace ℝ (Fin N), TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => inner ℝ u (Y n ω)) atTop id (fun _ => P)
      (gaussianReal 0 (∑ i, ∑ j, u i * Cov i j * u j).toNNReal)) :
    TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 Cov) := by
  refine ⟨hY, aemeasurable_id, ProbabilityMeasure.tendsto_of_tendsto_charFun (fun u => ?_)⟩
  have hu := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h u).tendsto 1
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hu ⊢
  have hqe : (WithLp.ofLp u) ⬝ᵥ Cov.mulVec (WithLp.ofLp u) = ∑ i, ∑ j, u i * Cov i j * u j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hq : 0 ≤ ∑ i, ∑ j, u i * Cov i j * u j := by
    have := hCov.dotProduct_mulVec_nonneg (WithLp.ofLp u)
    rw [star_trivial, hqe] at this
    exact this
  rw [charFun_multivariateGaussian hCov]
  rw [charFun_gaussianReal] at hu
  have e : ∀ n, charFun (P.map (Y n)) u = charFun (P.map (fun ω => inner ℝ u (Y n ω))) 1 :=
    fun n => charFun_map_inner P (Y n) (hY n) u
  simp_rw [e]
  convert hu using 2
  rw [Real.coe_toNNReal _ hq, ← hqe]
  simp
