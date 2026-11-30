-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.monomialChar_halfPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:27:05.540562+00:00
-- url     : https://prove2.me/submissions/2643fa32-73ad-454e-bfed-d0c7cc112cdb

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Theorems.hex_23.hex_46.Thm_GroundTheory_Automorphic_Spherical_rhoPair_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (l : Fin n → ℤ) : monomialChar l (halfPoint F n) = halfModulus F l := by
  rw [monomialChar_apply, halfModulus_eq, rhoPair, ← Finset.sum_neg_distrib,
    ← prod_zpow_eq_zpow_sum sqrtQ_ne_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, halfPoint, Units.val_mk0, halfModulus_eq, rhoPair_single,
    ← zpow_mul]
  congr 1
  ring
end GroundTheory.Automorphic.Spherical
