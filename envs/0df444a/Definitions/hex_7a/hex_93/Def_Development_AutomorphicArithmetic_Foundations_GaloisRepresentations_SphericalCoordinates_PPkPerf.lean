-- Prove2me | Definitions.hex_7a.hex_93.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkPerf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkPerf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:30:13.818496+00:00
-- url     : https://prove2.me/theorems/7a93e480-c23d-512b-9ee2-cfa8c083b6d1
-- title:
--   PPk Perf
-- statement:
--   Definitions and structural lemmas for PPk Perf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkPerf.lean

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2
noncomputable section
namespace UpperTheory.Gal.W2
section SlopeTestRemainingChoices
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
def mv (h : ∀ w : Fin G.m, Matrix (Fin G.n) (Fin G.n) (G.Fw w)) (z : Loc G) : Loc G :=
  fun w => h w *ᵥ z w
variable {D : Datum p} {L : Link D G} {β : G.Cˣ}
end SlopeTestRemainingChoices
end UpperTheory.Gal.W2


