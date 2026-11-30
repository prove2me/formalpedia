-- Prove2me | solution 1 for MarkovProcess.MixedPastFuture.pullbackCutCoordinates_splitAugmentedAbsolute
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T12:35:25.380217+00:00
-- url     : https://prove2.me/submissions/692bcf07-c34b-4663-a2f4-4c1bd75e2c92

import Definitions.hex_6b.hex_bc.Def_MarkovProcess_V3H_DenseTime_PhysicalReindex_4ed652de
import Definitions.hex_51.hex_d0.Def_MarkovProcess_V3H_FiniteTime_DenseTimeFiniteShift_11c70184
import Definitions.hex_2f.hex_ac.Def_MarkovProcess_V3H_FiniteTime_KernelMixedPullback_8cf93300
import Definitions.hex_7b.hex_26.Def_MarkovProcess_V3H_Path_DenseFiltration_62a9879d
import Definitions.hex_9c.hex_57.Def_MarkovProcess_V3H_Restart_MixedPastFuture_e5e8ccdc
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.LocallyFinite
import Theorems.hex_c5.hex_3c.Thm_MarkovProcess_MixedPastFuture_pullbackAbsolutePhysical_apply

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Mixed past-future coordinates and the cut factorization

This file merges the following former modules, one section each:

* `MixedPastFutureCoordinates`: Finite coordinates mixing a rational past and shifted future
* `MixedPastFutureCutCoordinates`: Finite mixed coordinates split at their rational terminal time
* `MixedPastFutureCutFactorization`: Factoring finite mixed past/future coordinates at a rational cut
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

namespace MarkovProcess

section MixedPastFutureCoordinates

open MeasureTheory


noncomputable section

namespace MixedPastFuture



































variable {alpha : Type*} [MeasurableSpace alpha]



end MixedPastFuture

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]











variable [MeasurableSpace alpha] [BorelSpace alpha]



end ContinuousPath

namespace ContinuousPath

variable {alpha : Type*} [PseudoMetricSpace alpha]



end ContinuousPath
end

end MixedPastFutureCoordinates

section MixedPastFutureCutCoordinates

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace MixedPastFuture

noncomputable section











































































variable {alpha : Type*}





variable [MeasurableSpace alpha]



















end
end MixedPastFuture

namespace SubMarkovKernelSemigroup
namespace IsConservative





end IsConservative
end SubMarkovKernelSemigroup

end MixedPastFutureCutCoordinates

section MixedPastFutureCutFactorization

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace SubMarkovKernelSemigroup
namespace IsConservative



end IsConservative
end SubMarkovKernelSemigroup

end MixedPastFutureCutFactorization

end MarkovProcess


open MarkovProcess
open MarkovProcess.MixedPastFuture
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Mixed past-future coordinates and the cut factorization

This file merges the following former modules, one section each:

* `MixedPastFutureCoordinates`: Finite coordinates mixing a rational past and shifted future
* `MixedPastFutureCutCoordinates`: Finite mixed coordinates split at their rational terminal time
* `MixedPastFutureCutFactorization`: Factoring finite mixed past/future coordinates at a rational cut
-/




open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory













































































variable {alpha : Type*}





variable [MeasurableSpace alpha]













namespace MarkovProcess.MixedPastFuture

end MarkovProcess.MixedPastFuture
open MarkovProcess.MixedPastFuture
theorem solution {alpha : Type*}
    (S : DenseTime) (I : Finset (Set.Iic S ⊕ DenseTime))
    (path : absolutePhysicalFinsetWithTerminal S I → alpha) :
    pullbackCutCoordinates S I (splitAugmentedAbsolute S I path) =
      pullbackAbsolutePhysical S I (restrictAugmentedAbsolute S I path) := by
  funext i
  rcases i with ⟨r | t, hi⟩
  · simp only [pullbackCutCoordinates, cutCoordinateIndex, splitAugmentedAbsolute,
      pullbackAbsolutePhysical_apply, restrictAugmentedAbsolute]
    apply congrArg path
    apply Subtype.ext
    change DenseTime.castOrderEmbedding r = DenseTime.castOrderEmbedding r
    rfl
  · by_cases ht : t = 0
    · subst t
      simp only [pullbackCutCoordinates, cutCoordinateIndex, ↓reduceDIte,
        splitAugmentedAbsolute, pullbackAbsolutePhysical_apply, restrictAugmentedAbsolute]
      apply congrArg path
      apply Subtype.ext
      change DenseTime.castOrderEmbedding S = DenseTime.castOrderEmbedding (S + 0)
      rw [add_zero]
    · simp only [pullbackCutCoordinates, cutCoordinateIndex, ht, ↓reduceDIte,
        splitAugmentedAbsolute, pullbackAbsolutePhysical_apply, restrictAugmentedAbsolute]
      apply congrArg path
      apply Subtype.ext
      change DenseTime.castOrderEmbedding (S + t) = DenseTime.castOrderEmbedding (S + t)
      rfl
