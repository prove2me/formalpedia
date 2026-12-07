-- Prove2me | Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:51.759608+00:00
-- url     : https://prove2.me/theorems/5bac2539-a6cd-527d-ba17-7b243cecc3bc
-- title:
--   Nsg Div Norm
-- statement:
--   Definitions and structural lemmas for Nsg Div Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NsgDivNorm.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilDilation
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end SlopeTestRemainingChoices
end GlobalTheory.CompanionTheory.WeilDilation


