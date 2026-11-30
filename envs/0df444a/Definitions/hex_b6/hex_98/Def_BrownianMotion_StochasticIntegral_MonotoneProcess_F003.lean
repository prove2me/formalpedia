-- Prove2me | Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003
-- name    : BrownianMotion_StochasticIntegral_MonotoneProcess_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:23.253684+00:00
-- url     : https://prove2.me/theorems/b698a1ec-24c1-5f0c-a098-ce1eb0e50fec
-- title:
--   BrownianMotion definitions: Monotone Process
-- statement:
--   This module preserves the definitions and supporting declarations in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L182-L215

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_57.hex_3e.Def_SourceProof_7a48f7e131ba745ff8600551
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.Probability.Kernel.Defs

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/

@[expose] public section

open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

/-- If `X : ι → Ω → ℝ` is a right continuous and monotone process, then for each `ω : Ω`, `X · ω` is
a `StieltjesFunction` defined on `ι`. -/
def StieltjesFunction.rightContMono (hcont : ∀ ω, IsRightContinuous (X · ω))
    (hmono : ∀ ω, Monotone (X · ω)) : Ω → StieltjesFunction ι :=
  fun ω => StieltjesFunction.mk (X · ω) (hmono ω)
    (fun i => continuousWithinAt_Ioi_iff_Ici.1 (hcont ω i))
/-- If `f : Ω → StieltjesFunction ι` satisfies for each `i`, `f · i` is measurable, then `f` defines
a kernel. -/
noncomputable def StieltjesFunction.kernel {f : Ω → StieltjesFunction ι}
    (hf : ∀ i, Measurable (f · i)) : ProbabilityTheory.Kernel Ω ι where
  toFun ω := (f ω).measure
  measurable' := _root_.Prove2MeSourceProof.h_7a48f7e131ba745ff8600551 hf
/-- If `X : ι → Ω → ℝ` is a right continuous, adapted, and monotone process, then `X` defines a
kernel that maps each `ω` to `(X · ω).measure`. -/
noncomputable def StieltjesFunction.kernelOfRightContAdaptedMono
    (ha : Adapted ℱ X) (hcont : ∀ ω, IsRightContinuous (X · ω)) (hmono : ∀ ω, Monotone (X · ω)) :
    Kernel Ω ι where
  toFun ω := (rightContMono hcont hmono ω).measure
  measurable' := by
    apply _root_.Prove2MeSourceProof.h_7a48f7e131ba745ff8600551
    simp_all [rightContMono, fun i => ha.measurable (i := i)]
end StieltjesKernel

namespace MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Measurability structure on `VectorMeasure`. -/
instance : MeasurableSpace (VectorMeasure ι E) :=
  ⨆ (s : Set ι) (_ : MeasurableSet s), (borel E).comap fun μ => μ s
end MeasureTheory.VectorMeasure

section StronglyMeasurableLim

variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]

variable [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]

end StronglyMeasurableLim

namespace BoundedVariationOn

variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

end BoundedVariationOn


