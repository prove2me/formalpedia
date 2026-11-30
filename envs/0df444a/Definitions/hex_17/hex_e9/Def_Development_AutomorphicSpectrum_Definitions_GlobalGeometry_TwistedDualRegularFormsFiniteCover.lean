-- Prove2me | Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:58:51.974944+00:00
-- url     : https://prove2.me/theorems/17e9dc4e-e08f-57a4-b5b4-0ce438f1e6fa
-- title:
--   Twisted Dual Regular Forms Finite Cover
-- statement:
--   Definitions and structural lemmas for Twisted Dual Regular Forms Finite Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/TwistedDualRegularFormsFiniteCover.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_6e.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CountAsm
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_c9.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_QuotientIsHausdorff
import Definitions.hex_17.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ChartSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Deg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open Classical in

def fundF (X : Data E r) : Set (V (nd X)) :=
  if h : ∃ FF, IsFundSet X (x0F X) FF then h.choose else ∅
def petU (X : Data E r) (la : Wt X.Ψ r) (P Q : Frame X.Ψ r → ℂ) : ℂ :=
  ∫ z in fundF X, P (cpt X (x0F X) z) * (starRingEnd ℂ) (Q (cpt X (x0F X) z)) *
    ((X.nfac la (cpt X (x0F X) z) ^ 2 : ℝ) : ℂ) ∂muF X (x0F X)
def pet (X : Data E r) (la : Wt X.Ψ r) (P Q : Frame X.Ψ r → ℂ) : ℂ :=
  petU X la P Q / (((covol X).toReal : ℝ) : ℂ)
end GlobalTheory.CompanionTheory.Ar.Deg


