-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.der_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:55.918595+00:00
-- url     : https://prove2.me/submissions/24ad10ef-e34b-4090-a92b-521d777d2d36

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
variable (R : Type*) [CommRing R] [Algebra R A]
theorem solution (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (p : σ)
    (x : A) : der R τ h hR p x = dv τ p x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold der; first | rfl | simp_all | ring | omega | grind | aesop)
