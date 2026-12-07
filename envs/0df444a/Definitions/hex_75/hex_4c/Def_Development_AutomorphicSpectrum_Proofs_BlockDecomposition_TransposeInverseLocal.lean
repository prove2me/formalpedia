-- Prove2me | Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:43.660719+00:00
-- url     : https://prove2.me/theorems/754cb8c2-0566-56de-8c01-0f3a2c8ddadd
-- title:
--   Transpose Inverse Local
-- statement:
--   Definitions and structural lemmas for Transpose Inverse Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLocal.lean

import Mathlib
import Definitions.hex_ca.hex_2e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_BaseChangeAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.TransposeInverse
open Ad3.R (G2 dia2 LInv)
end GlobalTheory.CompanionTheory.TransposeInverse
end


