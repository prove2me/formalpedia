-- Prove2me | Definitions.hex_bc.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerClassAddOfUnitSecAdd
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_KummerClassAddOfUnitSecAdd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:38:04.402055+00:00
-- url     : https://prove2.me/theorems/bcfe71c2-bdf5-5f0e-8df1-a6f928440e1f
-- title:
--   Kummer Class Add Of Unit Sec Add
-- statement:
--   Definitions and structural lemmas for Kummer Class Add Of Unit Sec Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerClassAddOfUnitSecAdd.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KumSExact
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_65.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EqOfUnitGlobalSectionEq
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC


