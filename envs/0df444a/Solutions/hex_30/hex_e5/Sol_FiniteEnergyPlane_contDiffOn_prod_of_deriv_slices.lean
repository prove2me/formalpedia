-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_prod_of_deriv_slices
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T19:37:27.760936+00:00
-- url     : https://prove2.me/submissions/e795e3cf-43f5-4247-b78b-f92dc5646511

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic
import Theorems.hex_98.hex_2c.Thm_FiniteEnergyPlane_hasDerivAt_fderivWithin_slice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

universe v w

theorem contDiffOn_prod_of_deriv_slices_aux {V : Type v} {X : Type (max v w)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (G : ℕ → ℝ × V → X)
    (h1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ ∞ (fun x => G k (τ, x)) S)
    (h2 : ∀ k a : ℕ, ContinuousOn
      (fun p : ℝ × V => iteratedFDerivWithin ℝ a (fun x => G k (p.1, x)) S p.2) (I ×ˢ S))
    (h3 : ∀ k, ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => G k (τ, p.2)) (G (k + 1) p) p.1) (n : ℕ) :
    ContDiffOn ℝ n (G 0) (I ×ˢ S) := by
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_convex hS hS'
  have hISu : UniqueDiffOn ℝ (I ×ˢ S) := hI.uniqueDiffOn.prod hSu
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    have := (continuousMultilinearCurryFin0 ℝ V X).continuous.comp_continuousOn (h2 0 0)
    refine this.congr fun q _ => ?_
    simp only [Function.comp_apply, iteratedFDerivWithin_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply]
  | succ n ih =>
    have hc : ∀ k, ContinuousOn (G k) (I ×ˢ S) := fun k => by
      have := (continuousMultilinearCurryFin0 ℝ V X).continuous.comp_continuousOn (h2 k 0)
      refine this.congr fun q _ => ?_
      simp only [Function.comp_apply, iteratedFDerivWithin_zero_eq_comp,
        LinearIsometryEquiv.apply_symm_apply]
    have hiter : ∀ k a : ℕ, ContinuousOn (fun p : ℝ × V => iteratedFDerivWithin ℝ a
        (fun x => fderivWithin ℝ (fun y => G k (p.1, y)) S x) S p.2) (I ×ˢ S) := fun k a => by
      have := (continuousMultilinearCurryRightEquiv' ℝ a V X).continuous.comp_continuousOn
        (h2 k (a + 1))
      refine this.congr fun q hq => ?_
      simp only [Function.comp_apply, iteratedFDerivWithin_succ_eq_comp_right hSu hq.2,
        LinearIsometryEquiv.apply_symm_apply]
    have hAc : ∀ k, ContinuousOn
        (fun p : ℝ × V => fderivWithin ℝ (fun y => G k (p.1, y)) S p.2) (I ×ˢ S) := fun k => by
      have := (continuousMultilinearCurryFin0 ℝ V (V →L[ℝ] X)).continuous.comp_continuousOn
        (hiter k 0)
      refine this.congr fun q _ => ?_
      simp only [Function.comp_apply, iteratedFDerivWithin_zero_eq_comp,
        LinearIsometryEquiv.apply_symm_apply]
    have hdiff : ∀ k, ∀ τ ∈ I, DifferentiableOn ℝ (fun x => G k (τ, x)) S := fun k τ hτ =>
      (h1 k τ hτ).differentiableOn (by simp)
    -- the total derivative
    have hD : ∀ p ∈ I ×ˢ S, HasFDerivWithinAt (G 0)
        ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (G 1 p) +
          (fderivWithin ℝ (fun y => G 0 (p.1, y)) S p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))
        (I ×ˢ S) p := by
      rintro ⟨τ₀, x⟩ hp
      rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have hAp := Metric.continuousWithinAt_iff.1 (hAc 0 _ hp) (c / 2) (half_pos hc)
      obtain ⟨δ, hδ, hAδ⟩ := hAp
      have hB := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 (h3 0 _ hp)) (half_pos hc)
      have hB2 : ∀ᶠ q : ℝ × V in 𝓝 (τ₀, x), ‖G 0 (q.1, x) - G 0 (τ₀, x) - (q.1 - τ₀) • G 1 (τ₀, x)‖
          ≤ c / 2 * ‖q.1 - τ₀‖ := continuous_fst.continuousAt.tendsto.eventually hB
      filter_upwards [mem_nhdsWithin_of_mem_nhds hB2,
        inter_mem_nhdsWithin (I ×ˢ S) (ball_mem_nhds (τ₀, x) hδ)] with q hq1 hq2
      obtain ⟨⟨hqI, hqS⟩, hqb⟩ := hq2
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hqb
      have hmv : ‖G 0 (q.1, q.2) - G 0 (q.1, x) -
          (fderivWithin ℝ (fun y => G 0 (τ₀, y)) S x) (q.2 - x)‖ ≤ c / 2 * ‖q.2 - x‖ := by
        refine (hS.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f := fun y => G 0 (q.1, y)) (f' := fun y => fderivWithin ℝ (fun y => G 0 (q.1, y)) S y)
          (φ := fderivWithin ℝ (fun y => G 0 (τ₀, y)) S x) ?_ ?_ ⟨hp.2, mem_ball_self hδ⟩
          ⟨hqS, hqb.2⟩
        · exact fun z hz => ((hdiff 0 q.1 hqI z hz.1).hasFDerivWithinAt).mono Set.inter_subset_left
        · intro z hz
          have := hAδ (x := (q.1, z)) ⟨hqI, hz.1⟩
            (by rw [Prod.dist_eq]; exact max_lt hqb.1 hz.2)
          rw [← dist_eq_norm]; exact le_of_lt this
      have heq : G 0 q - G 0 (τ₀, x) - ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (G 1 (τ₀, x)) +
          (fderivWithin ℝ (fun y => G 0 (τ₀, y)) S x).comp (ContinuousLinearMap.snd ℝ ℝ V))
            (q - (τ₀, x)) =
          (G 0 (q.1, q.2) - G 0 (q.1, x) - (fderivWithin ℝ (fun y => G 0 (τ₀, y)) S x) (q.2 - x)) +
          (G 0 (q.1, x) - G 0 (τ₀, x) - (q.1 - τ₀) • G 1 (τ₀, x)) := by
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          Prod.fst_sub, Prod.snd_sub, Prod.mk.eta]
        abel
      show ‖G 0 q - G 0 (τ₀, x) - _‖ ≤ _
      rw [heq]
      have hn1 : ‖q.1 - τ₀‖ ≤ ‖q - (τ₀, x)‖ := norm_fst_le (q - (τ₀, x))
      have hn2 : ‖q.2 - x‖ ≤ ‖q - (τ₀, x)‖ := norm_snd_le (q - (τ₀, x))
      refine (norm_add_le _ _).trans ((add_le_add hmv hq1).trans ?_)
      nlinarith
    have hA_n : ContDiffOn ℝ n (fun p : ℝ × V => fderivWithin ℝ (fun y => G 0 (p.1, y)) S p.2)
        (I ×ˢ S) :=
      ih (X := V →L[ℝ] X) (fun k p => fderivWithin ℝ (fun y => G k (p.1, y)) S p.2)
        (fun k τ hτ => (h1 k τ hτ).fderivWithin hSu (le_of_eq (by norm_cast))) hiter
        (fun k => hasDerivAt_fderivWithin_slice hI hS hS' (G k) (G (k + 1)) (hdiff k)
          (hdiff (k + 1)) (hc (k + 1)) (hAc (k + 1)) (h3 k))
    have hG1_n : ContDiffOn ℝ n (G 1) (I ×ˢ S) :=
      ih (fun k => G (k + 1)) (fun k => h1 (k + 1)) (fun k => h2 (k + 1)) (fun k => h3 (k + 1))
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hISu]
    refine ⟨fun q hq => (hD q hq).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    refine ContDiffOn.congr (f := fun p : ℝ × V =>
      (ContinuousLinearMap.fst ℝ ℝ V).smulRight (G 1 p) +
        (fderivWithin ℝ (fun y => G 0 (p.1, y)) S p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))
      ?_ (fun q hq => (hD q hq).fderivWithin (hISu q hq))
    exact (contDiffOn_const.smulRight hG1_n).add (hA_n.clm_comp contDiffOn_const)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

universe v' u'

/-- The same statement with the target space in an arbitrary universe. -/
theorem contDiffOn_prod_of_deriv_slices_gen {V : Type v'} {X : Type u'}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (G : ℕ → ℝ × V → X)
    (h1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ ∞ (fun x => G k (τ, x)) S)
    (h2 : ∀ k a : ℕ, ContinuousOn
      (fun p : ℝ × V => iteratedFDerivWithin ℝ a (fun x => G k (p.1, x)) S p.2) (I ×ˢ S))
    (h3 : ∀ k, ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => G k (τ, p.2)) (G (k + 1) p) p.1) (n : ℕ) :
    ContDiffOn ℝ n (G 0) (I ×ˢ S) := by
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_convex hS hS'
  let e : X ≃L[ℝ] ULift.{v'} X :=
    { (ULift.moduleEquiv (R := ℝ) (M := X)).symm with
      continuous_toFun := continuous_uliftUp
      continuous_invFun := continuous_uliftDown }
  haveI : CompleteSpace (ULift.{v'} X) :=
    (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance
  have key := contDiffOn_prod_of_deriv_slices_aux.{v', u'} (X := ULift.{v'} X) hI hS hS'
    (fun k p => e (G k p))
    (fun k τ hτ => e.contDiff.comp_contDiffOn (h1 k τ hτ))
    (fun k a => by
      have hc := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin a => V) X
        (ULift.{v'} X) (e : X →L[ℝ] ULift.{v'} X)).continuous.comp_continuousOn (h2 k a)
      refine hc.congr fun q hq => ?_
      exact e.iteratedFDerivWithin_comp_left (fun x => G k (q.1, x)) hSu hq.2 a)
    (fun k p hp => (e : X →L[ℝ] ULift.{v'} X).hasFDerivAt.comp_hasDerivAt p.1 (h3 k p hp)) n
  have h := e.symm.contDiff.comp_contDiffOn key
  exact h.congr fun q _ => (e.symm_apply_apply (G 0 q)).symm

end FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {V : Type*} {X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (G : ℕ → ℝ × V → X)
    (h1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ ∞ (fun x => G k (τ, x)) S)
    (h2 : ∀ k a : ℕ, ContinuousOn
      (fun p : ℝ × V => iteratedFDerivWithin ℝ a (fun x => G k (p.1, x)) S p.2) (I ×ˢ S))
    (h3 : ∀ k, ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => G k (τ, p.2)) (G (k + 1) p) p.1) (n : ℕ) :
    ContDiffOn ℝ n (G 0) (I ×ˢ S) := by
  exact FiniteEnergyPlane.contDiffOn_prod_of_deriv_slices_gen hI hS hS' G h1 h2 h3 n
