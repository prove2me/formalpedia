-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.zonalSpherical_torusPow_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:13.904391+00:00
-- url     : https://prove2.me/submissions/7c3a533f-bc01-4c48-ab35-4c8fef86a426

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_96.hex_17.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_right
import Theorems.hex_2f.hex_88.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_left
import Theorems.hex_c5.hex_9f.Thm_GroundTheory_Automorphic_GLnLocal_permGL_mem_integralGL
import Theorems.hex_0c.hex_af.Thm_GroundTheory_Automorphic_Spherical_permGL_conj_torusPow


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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) (μ' : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    zonalSpherical μ z (torusPow F n (μ' ∘ σ)) = zonalSpherical μ z (torusPow F n μ') := by
  rw [← permGL_conj_torusPow, zonalSpherical_mul_right z _ (permGL_mem_integralGL F n σ),
    zonalSpherical_mul_left z ((integralGL F n).inv_mem (permGL_mem_integralGL F n σ))]
end GroundTheory.Automorphic.Spherical
