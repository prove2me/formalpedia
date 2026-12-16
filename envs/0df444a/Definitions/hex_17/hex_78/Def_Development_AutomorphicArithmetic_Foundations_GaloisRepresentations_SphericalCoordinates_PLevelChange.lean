-- Prove2me | Definitions.hex_17.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PLevelChange
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PLevelChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:54:36.32039+00:00
-- url     : https://prove2.me/theorems/17784bc1-bf95-5574-b456-7c1fb9f4edfb
-- title:
--   PLevel Change
-- statement:
--   Definitions and structural lemmas for PLevel Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PLevelChange.lean

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
namespace UpperTheory.Gal.W2.levelStructure
section Group
variable {Γ : Type} [Group Γ]
end Group
section Form
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F}
noncomputable def mv {B : GlobalTheory.LKCx.Form G} (b : GlobalTheory.LKCx.Dat G v B.β) (k : G.GAf) : GlobalTheory.LKCx.Dat G v B.β :=
  ((b.1.1 * k, b.1.2), b.2)
noncomputable def wt (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (S : Set G.GAf) (B : GlobalTheory.LKCx.Form G)
    (a : GlobalTheory.LKCx.Dat G v B.β) : ℂ :=
  ∑ᶠ y : GlobalTheory.LKCx.grp G B.β, if Sees B S a y then
    c (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) (GlobalTheory.RootSumWeights.eigL G v B.β y a.2.1) else 0
end Form
end UpperTheory.Gal.W2.levelStructure


