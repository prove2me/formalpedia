-- Prove2me | solution 1 for LeblSCV.Holomorphic.holomorphic_comp
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:52.870051+00:00
-- url     : https://prove2.me/submissions/33852fe2-4443-4b8e-b8d2-f8953a4e81a9

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.RealDeriv
import Definitions.hex_d9.hex_77.Def_LeblSCV_Holomorphic_IsHolomorphicMapOn
import Theorems.hex_b2.hex_e4.Thm_LeblSCV_Holomorphic_holomorphic_contDiff_and_wirtinger_holomorphic

set_option autoImplicit false
set_option maxHeartbeats 1000000

open LeblSCV.Holomorphic Filter Topology
open scoped BigOperators

private theorem complex_differentiable_of_real_and_partials {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ}
    (hgR : DifferentiableAt ℝ g p)
    (hparts : ∀ k : Fin n, DifferentiableAt ℂ
      (fun t : ℂ => g (Function.update p k (p k + t))) 0) :
    DifferentiableAt ℂ g p := by
  classical
  let S : Fin n → ℂ →L[ℂ] (Fin n → ℂ) :=
    fun k => ContinuousLinearMap.single ℂ (fun _ : Fin n => ℂ) k
  let φ : Fin n → ℂ → ℂ := fun k t => g (p + S k t)
  have hφ : ∀ k, DifferentiableAt ℂ (φ k) 0 := by
    intro k
    have heq : (fun t : ℂ => g (Function.update p k (p k + t))) = φ k := by
      funext t
      change g (Function.update p k (p k + t)) = g (p + S k t)
      congr 1
      funext j
      by_cases hj : j = k
      · subst j; simp [φ, S]
      · simp [φ, S, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [← heq]
    exact hparts k
  let D : Fin n → ℂ →L[ℂ] ℂ := fun k => fderiv ℂ (φ k) 0
  let L : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin n, (D k).comp (ContinuousLinearMap.proj k)
  have hcoord (k : Fin n) :
      (fderiv ℝ g p).comp ((S k).restrictScalars ℝ) = (D k).restrictScalars ℝ := by
    have he : HasFDerivAt (fun t : ℂ => p + S k t) (S k) 0 :=
      (S k).hasFDerivAt.const_add p
    have hgRp : HasFDerivAt g (fderiv ℝ g p) (p + S k 0) := by
      simpa using hgR.hasFDerivAt
    exact (hgRp.comp 0 (he.restrictScalars ℝ)).unique
      ((hφ k).hasFDerivAt.restrictScalars ℝ)
  have hL : L.restrictScalars ℝ = fderiv ℝ g p := by
    apply ContinuousLinearMap.ext
    intro v
    change L v = (fderiv ℝ g p) v
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    calc
      ∑ k : Fin n, D k (v k) = ∑ k : Fin n, (fderiv ℝ g p) (S k (v k)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (congrArg (fun F : ℂ →L[ℝ] ℂ => F (v k)) (hcoord k)).symm
      _ = (fderiv ℝ g p) v := by
        rw [← map_sum]
        congr 1
        change ∑ k : Fin n, Pi.single k (v k) = v
        funext j
        simp
  exact (differentiableAt_iff_restrictScalars ℝ hgR).2 ⟨L, hL⟩

private theorem holomorphic_differentiableAt {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {g : (Fin n → ℂ) → ℂ} (hg : IsHolomorphicOn g U)
    {p : Fin n → ℂ} (hp : p ∈ U) : DifferentiableAt ℂ g p := by
  apply complex_differentiable_of_real_and_partials
  · exact ((holomorphic_contDiff_and_wirtinger_holomorphic hU hg).1.differentiableOn
      (by simp)).differentiableAt (hU.mem_nhds hp)
  · exact hg.2 p hp

private theorem holomorphic_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {g : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) :
    IsHolomorphicOn g U := by
  constructor
  · intro p hp
    have hgp : ContinuousAt g p := (hg.differentiableAt (hU.mem_nhds hp)).continuousAt
    have hevent : ∀ᶠ w in 𝓝 p, ‖g w‖ < ‖g p‖ + 1 :=
      hgp.norm.eventually_lt continuousAt_const (lt_add_one _)
    refine ⟨{w | ‖g w‖ < ‖g p‖ + 1}, hevent, ‖g p‖ + 1, ?_⟩
    intro w hw
    exact hw.1.le
  · intro p hp k
    have hpath : HasDerivAt
        (fun t : ℂ => Function.update p k (p k + t)) (Pi.single k (1 : ℂ)) 0 := by
      simpa [Function.comp_def] using!
        (hasDerivAt_update p k (p k)).scomp_of_eq 0
          ((hasDerivAt_id (0 : ℂ)).const_add (p k)) (by simp)
    have hgp : DifferentiableAt ℂ g (Function.update p k (p k + (0 : ℂ))) := by
      simpa using hg.differentiableAt (hU.mem_nhds hp)
    exact hgp.comp 0 hpath.differentiableAt

theorem solution {n m q : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V)
    {f : (Fin n → ℂ) → (Fin m → ℂ)} {g : (Fin m → ℂ) → (Fin q → ℂ)}
    (hfUV : Set.MapsTo f U V) (hf : IsHolomorphicMapOn f U) (hg : IsHolomorphicMapOn g V) :
    IsHolomorphicMapOn (g ∘ f) U := by
  have hfd : DifferentiableOn ℂ f U := by
    apply differentiableOn_pi.mpr
    intro k p hp
    exact (holomorphic_differentiableAt hU (hf k) hp).differentiableWithinAt
  have hgd : DifferentiableOn ℂ g V := by
    apply differentiableOn_pi.mpr
    intro k p hp
    exact (holomorphic_differentiableAt hV (hg k) hp).differentiableWithinAt
  have hcomp : DifferentiableOn ℂ (g ∘ f) U := hgd.comp hfd hfUV
  intro k
  exact holomorphic_of_differentiableOn hU (differentiableOn_pi.mp hcomp k)
