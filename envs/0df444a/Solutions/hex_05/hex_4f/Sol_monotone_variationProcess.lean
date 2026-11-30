-- Prove2me | solution 1 for monotone_variationProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:45:07.220244+00:00
-- url     : https://prove2.me/submissions/de3cd826-91f8-4f67-a0c2-ff5dfc07ee86

import Theorems.hex_80.hex_70.Thm_countable_ofPred_isolated_subtype
import Theorems.hex_44.hex_aa.Thm_countable_ofPred_isolated_within
import Theorems.hex_c9.hex_98.Thm_eVariationOn_eq_comp_val_of_dense
import Theorems.hex_ce.hex_3f.Thm_eVariationOn_eq_comp_val_of_dense_Iio
import Theorems.hex_9d.hex_2c.Thm_eVariationOn_eq_comp_val_of_dense_Ioi
import Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
import Theorems.hex_97.hex_ce.Thm_exists_isOpen_ordConnected_mem_subset
import Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
import Theorems.hex_d2.hex_fb.Thm_nhdsGT_subtype_eq_bot_iff
import Theorems.hex_c0.hex_9d.Thm_nhds_basis_isOpen_ordConnected
import Theorems.hex_4d.hex_43.Thm_variationProcess_nonneg
import Definitions.hex_9c.hex_83.Def_BrownianMotion_StochasticIntegral_VariationProcess_F000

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


theorem solution {X : ι → Ω → E} {ω : Ω}
    (hX : LocallyBoundedVariationOn (X · ω) univ) (a : ι) :
    Monotone fun t ↦ variationProcess X a t ω :=
  fun _ _ hst ↦ variationOnFromTo.monotoneOn hX (mem_univ a) (mem_univ _) (mem_univ _) hst
