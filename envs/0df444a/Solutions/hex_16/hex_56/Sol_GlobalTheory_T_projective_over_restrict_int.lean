-- Prove2me | solution 1 for GlobalTheory.T.projective_over_restrict_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:06:25.910137+00:00
-- url     : https://prove2.me/submissions/1a54c236-bee6-44ac-a141-f1bdc1d84922

import Mathlib
import Definitions.hex_2d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictInt
import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_fe.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictIntStatement
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_XR_isProjOver_comp_spMap_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o : Type) [CommRing o] [Module.Finite ℤ o] (X : Scheme.{0}) (s : X ⟶ Sp o), IsProjOver s → IsProjOver (s ≫ spMap (Int.castRingHom o)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.XR.isProjOver_comp_spMap_int | exact GlobalTheory.CompanionTheory.Ar.XR.isProjOver_comp_spMap_int | (intros; apply GlobalTheory.CompanionTheory.Ar.XR.isProjOver_comp_spMap_int <;> assumption)
end _root_.GlobalTheory.T
