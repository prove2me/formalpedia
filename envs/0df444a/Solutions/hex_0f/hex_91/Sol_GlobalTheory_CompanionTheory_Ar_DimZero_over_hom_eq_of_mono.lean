-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.DimZero.over_hom_eq_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:47.03906+00:00
-- url     : https://prove2.me/submissions/e672485a-6d38-4014-a97d-12227e2c87ce

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_e2.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.DimZero
namespace GlobalTheory.CompanionTheory.Ar.DimZero
theorem _root_.solution {S : Scheme.{0}} {T A : Over S} [Mono A.hom] (x y : T ⟶ A) : x = y := by
  ext1
  rw [← cancel_mono A.hom, Over.w x, Over.w y]
end GlobalTheory.CompanionTheory.Ar.DimZero
