-- Prove2me | Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:53.001329+00:00
-- url     : https://prove2.me/theorems/6ff61771-6284-51f0-afdc-2dad01adf1c8
-- title:
--   Set LIntegral Le Of Cover
-- statement:
--   Definitions and structural lemmas for Set LIntegral Le Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary
open scoped Pointwise ENNReal
namespace PositivityTheory.Rg.Rs.JSqIntGlue
section Tor
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Tor
section Cover
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
end Cover
end PositivityTheory.Rg.Rs.JSqIntGlue
namespace PositivityTheory.Rg.Rs
end PositivityTheory.Rg.Rs
end


