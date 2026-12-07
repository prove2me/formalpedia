-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.TiePrimes.mem_rv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:46:53.639466+00:00
-- url     : https://prove2.me/submissions/2c4987c4-73cc-4d29-b161-076fac1e2c32

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_a6.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d
import Theorems.hex_85.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_residue_eq_zero_iff
import Theorems.hex_cb.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_coe_dhP
import Theorems.hex_ab.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_eval__rv_96fab9c326eb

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
theorem _root_.solution {c : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p) {g : MRing J} {d : K → ℕ}
    (hg : IsMultiHomog g d) : g ∈ mCoordIdeal (rv h) ↔ ¬ unitAt ξ p (dh y c g) := by
  rw [mem_coord_iff' _ hg, eval₂_rv, residue_eq_zero_iff, coe_dhP]
end GlobalTheory.CompanionTheory.Ar.TiePrimes
