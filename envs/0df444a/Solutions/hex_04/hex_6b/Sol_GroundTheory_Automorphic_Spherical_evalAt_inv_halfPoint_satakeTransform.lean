-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_inv_halfPoint_satakeTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:16.544079+00:00
-- url     : https://prove2.me/submissions/c9ff7e39-a3a7-46b7-b49e-5f172cf3f909

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_a2.hex_19.Thm_GroundTheory_Automorphic_Spherical_evalAt_normalize
import Theorems.hex_cb.hex_81.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_apply
import Theorems.hex_4d.hex_29.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (h : SphericalHecke μ (F := F) (n := n)) :
    evalAt (halfPoint F n)⁻¹ (satakeTransform μ h) = ∫ g, (h : HeckeAlgebra μ) g ∂μ := by
  rw [satakeTransform_apply, evalAt_normalize, inv_mul_cancel, evalAt_satake,
    sphericalCharacter_apply, sphericalEigen]
  congr 1
  funext g
  rw [sphericalFun_unramifiedChar, map_one, mul_one]
end GroundTheory.Automorphic.Spherical
