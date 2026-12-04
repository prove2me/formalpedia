-- Prove2me | solution 1 for GlobalTheory.T.isOpen_geometricallyConnected_fibers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:20.06386+00:00
-- url     : https://prove2.me/submissions/6fe917d9-c97f-49b0-b0a0-04471d0bfb7d

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_d0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOpenGeometricallyConnectedFibers
import Definitions.hex_31.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOpenGeometricallyConnectedFibersStatement
import Theorems.hex_37.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isOpen_geometricallyConnected_fibres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] [IsNoetherianRing k] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G], Smooth G.hom → IsProper G.hom → IsOpen {x : PrimeSpectrum k | GeometricallyConnected (pullback.snd G.hom (spMap (algebraMap k x.asIdeal.ResidueField)))} := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Approx.isOpen_geometricallyConnected_fibres | exact GlobalTheory.CompanionTheory.Ar.Approx.isOpen_geometricallyConnected_fibres | (intros; apply GlobalTheory.CompanionTheory.Ar.Approx.isOpen_geometricallyConnected_fibres <;> assumption)
end _root_.GlobalTheory.T
