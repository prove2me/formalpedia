-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSB.norm_mul_of_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:24:38.799939+00:00
-- url     : https://prove2.me/submissions/0211b4de-5619-469c-a12e-b40e66d9c93d

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.WeilSB
theorem _root_.solution {u : E} (hu : Algebra.norm F u = 1) (x : E) :
    Algebra.norm F (x * u) = Algebra.norm F x := by
  rw [map_mul, hu, mul_one]
end GlobalTheory.CompanionTheory.WeilSB
