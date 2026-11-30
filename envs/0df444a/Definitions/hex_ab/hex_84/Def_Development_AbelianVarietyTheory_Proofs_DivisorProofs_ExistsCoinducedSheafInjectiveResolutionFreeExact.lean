-- Prove2me | Definitions.hex_ab.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:49.972342+00:00
-- url     : https://prove2.me/theorems/ab844cdd-3a1b-59a3-83da-c0f402b978ae
-- title:
--   Exists Coinduced Sheaf Injective Resolution Free Exact
-- statement:
--   Definitions and structural lemmas for Exists Coinduced Sheaf Injective Resolution Free Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoinducedSheafInjectiveResolutionFreeExact.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_e3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModuleStatement
import Definitions.hex_56.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftEtaleSheafOfLinearMapsExactStatement
import Definitions.hex_91.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC


