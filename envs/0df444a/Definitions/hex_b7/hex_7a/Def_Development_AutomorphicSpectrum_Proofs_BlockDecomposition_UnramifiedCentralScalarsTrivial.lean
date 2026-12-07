-- Prove2me | Definitions.hex_b7.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivial
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:33.271342+00:00
-- url     : https://prove2.me/theorems/b77a2c4b-e306-5f6c-9d27-49fe7c047b32
-- title:
--   Unramified Central Scalars Trivial
-- statement:
--   Definitions and structural lemmas for Unramified Central Scalars Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCentralScalarsTrivial.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_12.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSphericalNumberField
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.CenTheta
end GlobalTheory.CompanionTheory.CenTheta


