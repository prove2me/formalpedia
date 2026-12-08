-- Prove2me | Definitions.hex_37.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:10:19.121004+00:00
-- url     : https://prove2.me/theorems/37c8dc01-2934-5880-a4f6-065f46956b3d
-- title:
--   Lintegral Mul Right
-- statement:
--   Definitions and structural lemmas for Lintegral Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LintegralMulRight.lean

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open scoped ENNReal
namespace PositivityTheory.Rg.Rs.SmoothingSquareIntegrable
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
end PositivityTheory.Rg.Rs.SmoothingSquareIntegrable
end


