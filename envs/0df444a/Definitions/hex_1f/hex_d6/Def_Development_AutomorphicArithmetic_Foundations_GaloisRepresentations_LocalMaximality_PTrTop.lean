-- Prove2me | Definitions.hex_1f.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrTop
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrTop
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:56:46.760067+00:00
-- url     : https://prove2.me/theorems/1fd64d03-c63b-5e37-bba0-deaeac9cf4cd
-- title:
--   PTr Top
-- statement:
--   Definitions and structural lemmas for PTr Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PTrTop.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_1c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormulaStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUniqueStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_e0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleStandardOpensIffStatement
import Definitions.hex_ae.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


