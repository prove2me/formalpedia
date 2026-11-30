-- Prove2me | solution 1 for measurable_eVariationOn_of_continuousWithinAt_Iio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:26:41.456849+00:00
-- url     : https://prove2.me/submissions/873cc59c-1136-45d8-964e-cf95f662b130

import Theorems.hex_80.hex_70.Thm_countable_ofPred_isolated_subtype
import Theorems.hex_44.hex_aa.Thm_countable_ofPred_isolated_within
import Theorems.hex_c9.hex_98.Thm_eVariationOn_eq_comp_val_of_dense
import Theorems.hex_ce.hex_3f.Thm_eVariationOn_eq_comp_val_of_dense_Iio
import Theorems.hex_9d.hex_2c.Thm_eVariationOn_eq_comp_val_of_dense_Ioi
import Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
import Theorems.hex_97.hex_ce.Thm_exists_isOpen_ordConnected_mem_subset
import Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
import Theorems.hex_58.hex_f7.Thm_measurable_eVariationOn_of_continuousWithinAt_Ioi
import Theorems.hex_d2.hex_fb.Thm_nhdsGT_subtype_eq_bot_iff
import Theorems.hex_c0.hex_9d.Thm_nhds_basis_isOpen_ordConnected
import Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
import Definitions.hex_61.hex_b0.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F001
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# The variation process

## Main definitions

* `variationProcess`: the pathwise variation of `X` from a starting time `a`, as a process.

## Main results

* `measurable_eVariationOn_of_countable`: the variation of a family of functions over a countable
  set of points is measurable in the parameter.
* `measurable_eVariationOn_of_continuousWithinAt`, `..._of_continuousWithinAt_Ioi` and
  `..._of_continuousWithinAt_Iio`: the variation of a family of functions over a set `s` is
  measurable in the parameter, assuming continuous, right-continuous and left-continuous functions
  respectively. The first result assumes separability of the domain, the other two require it to be
  second countable.
* `variationProcess_nonneg`: for `a ≤ t` the variation process is nonnegative.
* `monotone_variationProcess`: the variation process of a path of locally bounded variation is
  monotone in time.
* `MeasureTheory.StronglyAdapted.measurable_variationProcess_of_continuous`,
  `..._of_continuousWithinAt_Ioi` and `..._of_continuousWithinAt_Iio`: for `a ≤ t`, the value at
  time `t` of the variation process of a strongly adapted process is `𝓕 t`-measurable, assuming
  continuous, right-continuous and left-continuous paths respectively.

-/


open MeasureTheory Set TopologicalSpace
open scoped Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

variable [LinearOrder ι] [PseudoEMetricSpace E]



variable [TopologicalSpace ι]

section Separable

end Separable


theorem solution [OrderTopology ι]
    [SecondCountableTopology ι] {s : Set ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ s, StronglyMeasurable[mΩ] (X i))
    (hcont : ∀ ω, ∀ i ∈ s, ContinuousWithinAt (X · ω) (s ∩ Iio i) i) :
    Measurable[mΩ] fun ω ↦ eVariationOn (X · ω) s := by
  have hdual : ∀ ω, eVariationOn (fun i ↦ X (OrderDual.ofDual i) ω) (OrderDual.ofDual ⁻¹' s)
    = eVariationOn (X · ω) s := fun ω ↦ eVariationOn.comp_ofDual (X · ω) s
  simpa [hdual] using measurable_eVariationOn_of_continuousWithinAt_Ioi
    (s := OrderDual.ofDual ⁻¹' s) (X := fun i ↦ X (OrderDual.ofDual i)) hX hcont
