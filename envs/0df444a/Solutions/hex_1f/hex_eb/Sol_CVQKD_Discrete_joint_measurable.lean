-- Prove2me | solution 1 for CVQKD.Discrete.joint_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:10.612303+00:00
-- url     : https://prove2.me/submissions/1a0ba7fa-111a-40fe-b4eb-b41139cccd28

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized

noncomputable section

section
/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal

open MeasureTheory Filter
open scoped Topology

private theorem update_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : (H →L[ℂ] H) × (G →L[ℂ] H) × (H →L[ℂ] G) =>
      update p.1 p.2.1 δ p.2.2) := by
  let X := (H →L[ℂ] H) × (G →L[ℂ] H) × (H →L[ℂ] G)
  have hc : Continuous (fun p : X => (adjoint p.2.1).comp p.2.1) :=
    (adjoint.continuous.comp continuous_snd.fst).clm_comp continuous_snd.fst
  have hs : Continuous (fun p : X => gapOp p.1) :=
    (continuous_fst.norm.smul continuous_const).sub continuous_fst
  have ht : Continuous (fun p : X => gapOp ((adjoint p.2.1).comp p.2.1)) :=
    (hc.norm.smul continuous_const).sub hc
  exact (((hc.norm.add continuous_fst.norm).add continuous_const).inv₀ (fun p => by
    change ‖(adjoint p.2.1).comp p.2.1‖ + ‖p.1‖ + δ ≠ 0
    positivity)).smul
      (((ht.clm_comp continuous_snd.snd).add (continuous_snd.snd.clm_comp hs)).add
        ((adjoint.continuous.comp continuous_snd.fst).clm_comp continuous_fst))

variable {X : Type*} [MeasurableSpace X] {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
  (hS : ∀ x, (S x).IsPositive)
  (hs : StronglyMeasurable S) (ha : StronglyMeasurable A)

include hs ha in
private theorem regularized_measurable {δ : ℝ} (hδ : 0 < δ) :
    StronglyMeasurable (fun x => regularizedAdjoint (hS x) (A x) hδ) := by
  let f (k : ℕ) (x : X) := (update (S x) (A x) δ)^[k] 0
  have hf (k : ℕ) : StronglyMeasurable (f k) := by
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      unfold f
      simp only [Function.iterate_succ_apply']
      have h := (update_continuous (H := H) (G := G) hδ).comp_stronglyMeasurable
        (hs.prodMk (ha.prodMk ih))
      change StronglyMeasurable (fun x => update (S x) (A x) δ (f k x)) at h
      exact h
  apply stronglyMeasurable_of_tendsto atTop hf
  exact tendsto_pi_nhds.mpr fun x =>
    (update_contraction (hS x) (A x) hδ).tendsto_iterate_fixedPoint 0
end CVQKD.Discrete
end

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
  (hS : ∀ x, (S x).IsPositive)
  (hs : StronglyMeasurable S) (ha : StronglyMeasurable A)
include hs ha

theorem solution :
    StronglyMeasurable (fun x => jointAmplitude (hS x) (A x)) := by
  have hm : StronglyMeasurable (fun x => jointAdjoint (hS x) (A x)) := by
    apply stronglyMeasurable_of_tendsto atTop
      (fun k => regularized_measurable hS hs ha (regScale_pos k))
    exact tendsto_pi_nhds.mpr fun x => joint_limit (hS x) (A x)
  exact adjoint.continuous.comp_stronglyMeasurable hm
