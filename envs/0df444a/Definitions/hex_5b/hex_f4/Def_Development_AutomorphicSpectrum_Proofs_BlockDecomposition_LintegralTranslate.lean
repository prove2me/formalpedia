-- Prove2me | Definitions.hex_5b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTranslate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:57:47.783423+00:00
-- url     : https://prove2.me/theorems/5bf423ce-971a-516a-bf99-54c3880f4716
-- title:
--   Lintegral Translate
-- statement:
--   Definitions and structural lemmas for Lintegral Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTranslate.lean

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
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
open NumberField IsDedekindDomain MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB
namespace GlobalTheory.CompanionTheory.CentRe
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
end GlobalTheory.CompanionTheory.CentRe
end


