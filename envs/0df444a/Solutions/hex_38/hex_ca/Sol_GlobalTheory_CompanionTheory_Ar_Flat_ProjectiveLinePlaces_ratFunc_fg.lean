-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.ratFunc_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:11:27.431876+00:00
-- url     : https://prove2.me/submissions/4771c536-a480-4704-a327-78646656ec38

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open IsDedekindDomain Polynomial Crv.Inhab
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
theorem _root_.solution : (⊤ : IntermediateField k (RatFunc k)).FG := by
  refine ⟨{RatFunc.X}, ?_⟩
  simpa using RatFunc.adjoin_X (K := k)
end GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
