-- Prove2me | solution 1 for OAI.Problem356.Geometry.finite_disjoint_closedBalls_subset
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T22:08:06.953824+00:00
-- url     : https://prove2.me/submissions/89598c67-0d07-4629-99e5-b68d206ccb5f

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward

open OAI OAI.Problem356
universe uIndex uX
open Filter Metric Set
theorem h41_unif {ι : Type*} [Finite ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · have := Fintype.ofFinite ι
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i₀, hr i₀, fun i => hi₀ i (Finset.mem_univ i)⟩

theorem h41_disj {ι : Type*} {X : Type*} [Finite ι] [MetricSpace X]
    (a : ι → X) (ha : Function.Injective a) :
    ∃ δ : ℝ, 0 < δ ∧ Pairwise (fun i j =>
      Metric.closedBall (a i) δ ∩ Metric.closedBall (a j) δ = ∅) := by
  obtain ⟨δ, hδ, hle⟩ := h41_unif (ι := {p : ι × ι // p.1 ≠ p.2})
    (fun p => dist (a p.1.1) (a p.1.2) / 3)
    (fun p => by have := dist_pos.mpr (ha.ne p.2); positivity)
  refine ⟨δ, hδ, fun i j hij => ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have h3 := hle ⟨(i, j), hij⟩
  have h4 := dist_triangle_right (a i) (a j) z
  have h5 := dist_pos.mpr (ha.ne hij)
  simp only at h3
  rw [dist_comm (a i) z, dist_comm (a j) z] at h4
  linarith

theorem solution {ι : Type uIndex} {X : Type uX} [Finite ι]
    [MetricSpace X] (a : ι → X) (ha : Function.Injective a)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (haU : ∀ i, a i ∈ U i) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, closedBall (a i) δ ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (closedBall (a i) δ) (closedBall (a j) δ)) := by
  obtain ⟨δ, hδ, h⟩ := h41_disj a ha
  have hε : ∀ i, ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall (a i) ε ⊆ U i := by
    intro i
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU i) (a i) (haU i)
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩
  choose ε hε hεU using hε
  obtain ⟨η, hη, hηle⟩ := h41_unif ε hε
  refine ⟨min δ η, lt_min hδ hη, fun i => (Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans (hηle i))).trans (hεU i), fun i j hij => ?_⟩
  show Disjoint _ _
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.subset_empty_iff, ← h hij]
  exact Set.inter_subset_inter (Metric.closedBall_subset_closedBall (min_le_left _ _))
    (Metric.closedBall_subset_closedBall (min_le_left _ _))

