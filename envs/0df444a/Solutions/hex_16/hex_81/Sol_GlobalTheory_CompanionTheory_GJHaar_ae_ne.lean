-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.ae_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:55.951102+00:00
-- url     : https://prove2.me/submissions/403c02d1-9003-4c90-a7ca-fdbec44fbb83

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution (ψ : AddChar F Circle) : ∀ᵐ r ∂LFS.vol2 ψ, r (1 : Fin 2) ≠ 0 := by
  have : LFS.vol2 ψ {r | r (1 : Fin 2) = 0} = 0 := by
    unfold LFS.vol2
    exact Measure.pi_hyperplane _ 1 0
  exact measure_eq_zero_iff_ae_notMem.1 this
end GlobalTheory.CompanionTheory.GJHaar
