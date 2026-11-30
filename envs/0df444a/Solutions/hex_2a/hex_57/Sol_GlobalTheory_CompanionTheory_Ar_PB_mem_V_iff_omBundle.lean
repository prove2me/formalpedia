-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.mem_V_iff_omBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T09:38:44.683775+00:00
-- url     : https://prove2.me/submissions/0bd31f2a-25ad-40a5-8d2e-c9e4af64c724

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_c9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatRestrictComapSpan
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVBOn_dual_and_bidual
import Theorems.hex_42.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Lat_restrict_isVBOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {x : (Σ k, J k) → Ω}
    (𝔐 : HodgeCpt Y S x) (τ : CMType H) (q : Cpt 𝔐.ξ) (e : 𝔐.Vgen (.inr τ)) :
    (e : 𝔐.Li) ∈ 𝔐.V (.inr τ) q ↔ ∀ φ ∈ omBundle 𝔐 τ q, φ e ∈ regAt 𝔐.ξ q :=
  (Lat.isVBOn_dual_and_bidual _ _ _ _ _ _ _ (Lat.restrict_isVBOn _ _ _ _ _ _ _ _ (𝔐.vb (.inr τ))).1).2 q trivial e
end GlobalTheory.CompanionTheory.Ar.PB
