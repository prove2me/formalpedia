-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.frMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:25.486726+00:00
-- url     : https://prove2.me/submissions/81ed74af-ea4f-4f28-9c7e-e07450a34c83

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (s : R)
variable (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away s L] [Algebra K L] [IsScalarTower K R L]
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (g : R) : frMap (K := K) s L 0 g = algebraMap R L g := by
  rw [frMap_apply, pow_zero, mul_one]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
