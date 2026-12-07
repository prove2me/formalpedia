-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.mp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:53.846596+00:00
-- url     : https://prove2.me/submissions/e681cc7d-c8c7-429e-ad1d-265487e60817

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
theorem _root_.solution (a : Fˣ) (s t : ℂ) : mp a (s + t) = mp a s * mp a t := by
  have hm : ((modulus (a : F) : ℝ) : ℂ) ≠ 0 := by
    have := modulus_ne_zero a.ne_zero
    exact_mod_cast this
  exact Complex.cpow_add _ _ hm
end GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
