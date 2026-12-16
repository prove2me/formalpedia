-- Prove2me | Definitions.hex_ff.hex_59.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushAsm
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:57:15.190248+00:00
-- url     : https://prove2.me/theorems/ff598479-72cb-5d13-b7bb-276685f07c27
-- title:
--   Deg Push Asm
-- statement:
--   Definitions and structural lemmas for Deg Push Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushAsm.lean

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_0e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportionalStatement
import Definitions.hex_76.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealAgreementStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
section
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)]
end
end SheetDecomposition


