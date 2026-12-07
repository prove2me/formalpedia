-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:01.171465+00:00
-- url     : https://prove2.me/submissions/8e0b7367-b3a5-42f5-b5cf-98966e5a2732

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
variable {τ : A →+* MvPowerSeries σ A}
variable (R : Type*) [CommRing R] [Algebra R A]
theorem solution (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (β : σ →₀ ℕ) :
    itD R hi hR ∅ β = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
