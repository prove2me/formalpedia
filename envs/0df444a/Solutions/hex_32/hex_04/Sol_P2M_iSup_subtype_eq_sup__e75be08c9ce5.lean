-- Prove2me | solution 1 for P2M_iSup_subtype_eq_sup__e75be08c9ce5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:29.320198+00:00
-- url     : https://prove2.me/submissions/d0e6f809-422e-496c-ab00-a4ff88fda37b

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
omit [PseudoMetricSpace A]
theorem _root_.solution {T : Finset A} (hT : T.Nonempty) (f : A → ℝ) :
    ⨆ (t : T), f t = T.sup' hT f := by
  haveI : Nonempty T := hT.to_subtype
  haveI : Fintype T := Finset.fintypeCoeSort T
  have h := Finset.sup'_univ_eq_ciSup (α := ℝ) (ι := T) (f ∘ Subtype.val)
  simp only [Function.comp_apply] at h
  rw [← h]
  apply le_antisymm
  · apply Finset.sup'_le
    intro ⟨t, ht⟩ _
    exact Finset.le_sup' f ht
  · apply Finset.sup'_le
    intro t ht
    exact Finset.le_sup' (f := fun (x : T) => f x) (Finset.mem_univ (⟨t, ht⟩ : T))
