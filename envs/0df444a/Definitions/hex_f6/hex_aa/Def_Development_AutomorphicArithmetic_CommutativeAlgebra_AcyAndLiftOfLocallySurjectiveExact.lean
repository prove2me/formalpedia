-- Prove2me | Definitions.hex_f6.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyAndLiftOfLocallySurjectiveExact
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_AcyAndLiftOfLocallySurjectiveExact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:07:53.064304+00:00
-- url     : https://prove2.me/theorems/f6aaec38-4f7c-5b47-9884-608323253dfa
-- title:
--   Acy And Lift Of Locally Surjective Exact
-- statement:
--   Definitions and structural lemmas for Acy And Lift Of Locally Surjective Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyAndLiftOfLocallySurjectiveExact.lean

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_d6.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSuppOfSectionsV
import Definitions.hex_e7.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMiddleOfShortExact
import Definitions.hex_a3.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyRightOfShortExact
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToMiddleOfShortExactAcy
import Definitions.hex_36.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToKernelOfShortExactVanishingSecti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc


