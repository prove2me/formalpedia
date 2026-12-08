-- Prove2me | Definitions.hex_ef.hex_89.Def_FueterPolyaConjecture_Arithmetic_blockSize
-- name    : FueterPolyaConjecture_Arithmetic_blockSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:33.013424+00:00
-- url     : https://prove2.me/theorems/ef89ff26-0ce3-5751-99a9-01a816894a30
-- title:
--   Block size constant
-- statement:
--   A natural number function of $k$ combining $\kappa_1$ with two other constants.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:93

import Mathlib
import Definitions.hex_c9.hex_f1.Def_Common_Arithmetic_normFormConstant
import Definitions.hex_85.hex_eb.Def_Common_Arithmetic_primitiveElementConstant
import Definitions.hex_95.hex_7a.Def_FueterPolyaConjecture_Arithmetic_kappa1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + Common.Arithmetic.normFormConstant k + Common.Arithmetic.primitiveElementConstant k)


