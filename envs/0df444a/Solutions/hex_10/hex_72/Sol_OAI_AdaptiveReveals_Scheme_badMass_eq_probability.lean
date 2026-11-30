-- Prove2me | solution 1 for OAI.AdaptiveReveals.Scheme.badMass_eq_probability
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T21:06:06.23399+00:00
-- url     : https://prove2.me/submissions/e2db1826-2dc6-498e-ac5d-8f3321e5abd8

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay
import Definitions.hex_5c.hex_78.Def_OAI_Probability_CriticalZ3_RelayProbability
import Definitions.hex_69.hex_b1.Def_OAI_Probability_CriticalZ3_FiniteTrails
import Definitions.hex_ba.hex_d1.Def_OAI_Probability_CriticalZ3_PlanarBoundary
import Definitions.hex_1e.hex_d7.Def_OAI_Probability_CriticalZ3_Matching
import Definitions.hex_68.hex_6c.Def_OAI_Probability_CriticalZ3_Peierls
import Definitions.hex_8b.hex_11.Def_OAI_Probability_CriticalZ3_Coarse
import Definitions.hex_2d.hex_5b.Def_OAI_Probability_CriticalZ3_AdaptiveReveals

open OAI OAI.AdaptiveReveals OAI.AdaptiveReveals.Scheme
universe uF
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open _root_.MeasureTheory ProbabilityTheory Classical
open InfiniteConditioning
variable {E V S : Type} [Countable E] [DecidableEq V]
variable (P : Scheme E V S)


omit [DecidableEq V] in
theorem solution (s : S) : P.badMass s =
    (ProductCylinder.law (P.parameter s)).real
      {ω | P.bad s ((P.reveal s).restrict ω) = true} := by
  classical
  set J := P.reveal s
  set μ := ProductCylinder.law (P.parameter s)
  have hpat : ∀ a : J → Bool, pattern J (ProductCylinder.extend J a) = (fun ω : E → Bool => J.restrict ω) ⁻¹' {a} := by
    intro a
    ext ω
    simp only [pattern, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, ProductCylinder.extend]
    constructor
    · intro h; funext e; have := h e.1 e.2; simpa [e.2] using this
    · intro h e he; rw [← h]; simp [he]
  have hset : {ω | P.bad s (J.restrict ω) = true} =
      (fun ω : E → Bool => J.restrict ω) ⁻¹' ((Finset.univ.filter (fun a : J → Bool => P.bad s a = true) : Finset _) : Set (J → Bool)) := by
    ext ω; simp
  unfold badMass weight
  rw [hset, ← sum_measureReal_preimage_singleton _ (fun y _ =>
    (Finset.measurable_restrict (X := fun _ : E => Bool) J) (measurableSet_singleton y)), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [hpat]

