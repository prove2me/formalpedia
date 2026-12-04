-- Prove2me | Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:11:31.52112+00:00
-- url     : https://prove2.me/theorems/4c3fef50-8530-51fc-aab8-9f5b43f6e846
-- title:
--   Exists Normed
-- statement:
--   Definitions and structural lemmas for Exists Normed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/NormalisedExistence/ExistsNormed.lean

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_07.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAddHaarMeasureUnipMeasure
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
namespace PositivityTheory.Rg.Rs.JDict
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
section CT
variable (E) (N r : ℕ)
omit [IsTotallyComplex E]
end CT
end PositivityTheory.Rg.Rs.JDict
namespace PositivityTheory.Rg.Rs
end PositivityTheory.Rg.Rs
end


