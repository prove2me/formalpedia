-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.homogAt_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:12:52.534578+00:00
-- url     : https://prove2.me/submissions/37a57aa4-c70c-429a-9de6-895688b9d770

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {σ : Type*}
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
theorem _root_.solution (i : σ) (G : MvPolynomial σ ℤ) :
    (homogAt i G).IsHomogeneous G.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hle : m ≤ G.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h := (isHomogeneous_X_pow (R := ℤ) i (G.totalDegree - m)).mul
    (homogeneousComponent_isHomogeneous m G)
  rwa [Nat.sub_add_cancel hle] at h
end GlobalTheory.CompanionTheory.Ar.FormFamilies
