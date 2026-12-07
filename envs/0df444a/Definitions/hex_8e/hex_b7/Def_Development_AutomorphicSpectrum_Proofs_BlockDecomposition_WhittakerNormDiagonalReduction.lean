-- Prove2me | Definitions.hex_8e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReduction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:21.533222+00:00
-- url     : https://prove2.me/theorems/8eb78fb4-25f0-5d72-ba49-b630a57dabef
-- title:
--   Whittaker Norm Diagonal Reduction
-- statement:
--   Definitions and structural lemmas for Whittaker Norm Diagonal Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReduction.lean

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.MajIwa
end GlobalTheory.CompanionTheory.MajIwa


