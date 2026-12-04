-- Prove2me | Definitions.hex_1b.hex_03.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPtFibre
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPtFibre
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:58:19.953067+00:00
-- url     : https://prove2.me/theorems/1b039c85-6e54-5705-945c-8e551de5debc
-- title:
--   PPt Fibre
-- statement:
--   Definitions and structural lemmas for PPt Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPtFibre.lean

import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2
section
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ} {ρ : O →+* Matrix (Fin g) (Fin g) ℂ} {D : PLat O bar}
  {X : Scheme.{0}} {s : X ⟶ Sp ℂ} {A : Over X} [GrpObj A] (S : Sheet s A D ρ) (k : ℕ)
end


