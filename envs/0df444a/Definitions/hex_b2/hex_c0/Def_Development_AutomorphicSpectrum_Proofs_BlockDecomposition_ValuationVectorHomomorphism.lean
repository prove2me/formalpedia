-- Prove2me | Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:53.604783+00:00
-- url     : https://prove2.me/theorems/b2c0a8b2-550c-51d8-ac0c-762a71bac93e
-- title:
--   Valuation Vector Homomorphism
-- statement:
--   Definitions and structural lemmas for Valuation Vector Homomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationVectorHomomorphism.lean

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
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
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.FexTheta.VKMap
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
end GlobalTheory.CompanionTheory.FexTheta.VKMap


