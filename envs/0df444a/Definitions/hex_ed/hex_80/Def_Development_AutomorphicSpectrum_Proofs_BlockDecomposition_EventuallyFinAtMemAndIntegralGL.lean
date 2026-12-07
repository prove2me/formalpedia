-- Prove2me | Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:51.840605+00:00
-- url     : https://prove2.me/theorems/ed8073e9-777b-5c4f-ab58-541b095decec
-- title:
--   Eventually Fin At Mem And Integral GL
-- statement:
--   Definitions and structural lemmas for Eventually Fin At Mem And Integral GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyFinAtMemAndIntegralGL.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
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
namespace GlobalTheory.CompanionTheory.AdelicIntegral
end GlobalTheory.CompanionTheory.AdelicIntegral


