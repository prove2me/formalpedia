-- Prove2me | Definitions.hex_39.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupGeneration
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupGeneration
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:02.193207+00:00
-- url     : https://prove2.me/theorems/3912e50d-2bcf-4bdc-b8fd-f3c5e1bf1457
-- title:
--   Stable Hopf Order Subgroup Generation
-- statement:
--   Definitions and structural lemmas for Stable Hopf Order Subgroup Generation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/StableHopfOrderSubgroupGeneration.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_9b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderIdealsEqTopStatement
import Definitions.hex_ad.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupQuotientStatement
import Definitions.hex_87.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupLengthStatement
import Definitions.hex_be.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGeneratesStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace GlobalTheory.CompanionTheory.Ar.GR
end GlobalTheory.CompanionTheory.Ar.GR


