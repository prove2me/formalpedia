-- Prove2me | solution 1 for DeGiorgi.hasWeakPartials_of_global_smoothApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:47.610749+00:00
-- url     : https://prove2.me/submissions/c89f98dc-17aa-4931-ad81-b6852093bed6

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff
import Theorems.hex_d2.hex_21.Thm_DeGiorgi_HasWeakPartialDeriv_of_eLpNormApprox_p
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ} {G : E → E} {Φ : ℕ → E → ℝ}
    (hv_memLp : MemLp v (ENNReal.ofReal p) volume)
    (hG_memLp : ∀ i : Fin d, MemLp (fun x => G x i) (ENNReal.ofReal p) volume)
    (hΦ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n))
    (hΦ_cpt : ∀ n, HasCompactSupport (Φ n))
    (hΦ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => Φ n x - v x) (ENNReal.ofReal p) volume)
        atTop (nhds 0))
    (hΦ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) :
    ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) v Set.univ := by
  let _ := (inferInstance : NeZero d)
  intro i
  have hΦ_wd : ∀ n, HasWeakPartialDeriv i
      (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1)) (Φ n) Set.univ := by
    intro n
    simpa using (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i) (f := Φ n)
      isOpen_univ ((hΦ_smooth n).of_le (by simp)))
  have hΦ_fun_memLp : ∀ n, MemLp (fun x => Φ n x - v x) (ENNReal.ofReal p) volume := by
    intro n
    exact ((hΦ_smooth n).continuous.memLp_of_hasCompactSupport (hΦ_cpt n)).sub hv_memLp
  have hΦ_grad_memLp : ∀ n,
      MemLp (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
        (ENNReal.ofReal p) volume := by
    intro n
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1)) :=
      (hΦ_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.clm_apply contDiff_const
    exact (hderiv_smooth.continuous.memLp_of_hasCompactSupport
      ((hΦ_cpt n).fderiv_apply (𝕜 := ℝ) _)).sub (hG_memLp i)
  exact HasWeakPartialDeriv.of_eLpNormApprox_p (d := d) (Ω := Set.univ) isOpen_univ hp
    (by simpa using hv_memLp) (by simpa using hG_memLp i)
    hΦ_wd (fun n => by simpa using hΦ_fun_memLp n) (by simpa using hΦ_fun)
    (fun n => by simpa using hΦ_grad_memLp n) (by simpa using hΦ_grad i)
end DeGiorgi
