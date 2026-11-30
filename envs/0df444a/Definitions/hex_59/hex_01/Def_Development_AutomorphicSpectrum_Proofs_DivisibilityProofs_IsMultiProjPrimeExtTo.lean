-- Prove2me | Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:56:04.429747+00:00
-- url     : https://prove2.me/theorems/59010218-500e-55ea-95e2-413fd85fe4e9
-- title:
--   Is Multi Proj Prime Ext To
-- statement:
--   Definitions and structural lemmas for Is Multi Proj Prime Ext To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/IsMultiProjPrimeExtTo.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
namespace GlobalTheory.CompanionTheory.Ar.Num.ZpModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} (ι : K → Type) (p : Nat.Primes)
abbrev consts : Submonoid (MRing ι ℤ) :=
  (Ideal.span {((p : ℕ) : ℤ)}).primeCompl.map (C : ℤ →+* MRing ι ℤ)
theorem isLocalization_consts : IsLocalization (consts ι p) (MRing ι (ZP p)) :=
  MvPolynomial.isLocalization _ _
attribute [local instance] isLocalization_consts
variable {ι} {P : Ideal (MRing ι ℤ)}
def quotHom (P : Ideal (MRing ι ℤ)) : (MRing ι ℤ ⧸ P) →+* (MRing ι (ZP p) ⧸ extTo (ZP p) P) :=
  Ideal.quotientMap _ (MvPolynomial.map (Int.castRingHom (ZP p))) Ideal.le_comap_map
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
end
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel


