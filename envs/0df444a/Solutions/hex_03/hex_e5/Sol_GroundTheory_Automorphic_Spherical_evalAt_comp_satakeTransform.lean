-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_comp_satakeTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:01.081325+00:00
-- url     : https://prove2.me/submissions/ec92920f-a60a-438c-a280-86a269162965

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_ed.hex_78.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_of_mem
import Theorems.hex_82.hex_05.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_mem_symmetric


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
theorem _root_.solution (z : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n))
    (h : SphericalHecke μ (F := F) (n := n)) :
    evalAt (z ∘ σ) (satakeTransform μ h) = evalAt z (satakeTransform μ h) :=
  evalAt_comp_of_mem (satakeTransform_mem_symmetric h) z σ
end GroundTheory.Automorphic.Spherical
