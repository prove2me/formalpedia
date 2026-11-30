-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.satakeTransform_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:31:08.189394+00:00
-- url     : https://prove2.me/submissions/c92f3fcb-2f30-4c07-bef2-30f0e7964a2e

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
import Theorems.hex_e1.hex_f7.Thm_UpperTheory_ConvolutionTheory_L1_normalize_congr
import Theorems.hex_9b.hex_99.Thm_UpperTheory_ConvolutionTheory_L1_satake_transport
import Theorems.hex_cb.hex_81.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  [MeasurableSpace (GL (Fin n) F')] [BorelSpace (GL (Fin n) F')]
  {m : Measure (GL (Fin n) F)} [m.IsHaarMeasure] {m' : Measure (GL (Fin n) F')} [m'.IsHaarMeasure]
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (e : GL (Fin n) F ≃* GL (Fin n) F')
    (hK : ∀ g, e g ∈ integralGL F' n ↔ g ∈ integralGL F n)
    (hl : ∀ g, iwasawaExponent F' n (e g) = iwasawaExponent F n g) (hq : qF F' = qF F)
    (hm : m.real (integralGL F n : Set (GL (Fin n) F)) = m'.real (integralGL F' n : Set (GL (Fin n) F')))
    (H : SphericalHecke m (F := F) (n := n)) (H' : SphericalHecke m' (F := F') (n := n))
    (hH : ∀ g, (H : HeckeAlgebra m) g = (H' : HeckeAlgebra m') (e g)) :
    satakeTransform m H = satakeTransform m' H' := by
  rw [satakeTransform_apply, satakeTransform_apply, satake_transport e hK hl hm H H' hH, normalize_congr hq]
end UpperTheory.ConvolutionTheory.L1
