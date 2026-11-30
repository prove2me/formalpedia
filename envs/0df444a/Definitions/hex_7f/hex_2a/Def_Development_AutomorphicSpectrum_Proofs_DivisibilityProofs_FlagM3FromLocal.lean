-- Prove2me | Definitions.hex_7f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocal
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3FromLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:47.631444+00:00
-- url     : https://prove2.me/theorems/7f2ac130-6234-5e9a-ad78-6012f284b06f
-- title:
--   Flag M3 From Local
-- statement:
--   Definitions and structural lemmas for Flag M3 From Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3FromLocal.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f7.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairSplitSumStatement
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_8b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberLinearStatement
import Definitions.hex_52.hex_48.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleSubstitutionStatement
import Definitions.hex_6c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberRenameStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagLocalM3
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ]
end
end GlobalTheory.CompanionTheory.Ar.Num.FlagLocalM3
namespace GlobalTheory.CompanionTheory.Ar.Num
end GlobalTheory.CompanionTheory.Ar.Num


