-- Prove2me | Definitions.hex_8f.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalMonomialOrder
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalMonomialOrder
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:10:12.788109+00:00
-- url     : https://prove2.me/theorems/8f262f2e-9589-5f0d-b7c8-b909eea21f30
-- title:
--   Exceptional Monomial Order
-- statement:
--   Definitions and structural lemmas for Exceptional Monomial Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/ExceptionalMonomialOrder.lean

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_33.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalDivisorChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
def totalDegree {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n
def powProd {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n
def chartMonomial {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - totalDegree f) * powProd (fun t : ↥(S.erase s) => x t.1) f
def chartMonomialIdeal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, totalDegree f ≤ c ∧ a = chartMonomial x S s c f}
end FunctorialResolution.EmbeddedResolution
end


