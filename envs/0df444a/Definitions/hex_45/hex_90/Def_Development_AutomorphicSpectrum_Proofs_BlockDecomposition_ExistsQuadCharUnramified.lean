-- Prove2me | Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:02.009087+00:00
-- url     : https://prove2.me/theorems/4590e1d6-b300-56b8-896f-48f3484dba7a
-- title:
--   Exists Quad Char Unramified
-- statement:
--   Definitions and structural lemmas for Exists Quad Char Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsQuadCharUnramified.lean

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SphTheta.UnramQuad
end GlobalTheory.CompanionTheory.SphTheta.UnramQuad


