-- Prove2me | Definitions.hex_56.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_Trinv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_Trinv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:56.51868+00:00
-- url     : https://prove2.me/theorems/56dbef32-d961-5eb2-ae6e-dd4a4f5683cf
-- title:
--   Trinv
-- statement:
--   Definitions and structural lemmas for Trinv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/Trinv.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_f0.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_StarBasic
import Definitions.hex_f1.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_StarClosure
import Definitions.hex_97.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DQuotDet
import Definitions.hex_03.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DStar
import Definitions.hex_00.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnopMemCH
import Definitions.hex_ee.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DTrCoeff
import Definitions.hex_a7.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPull
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_3f.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDetCH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct


