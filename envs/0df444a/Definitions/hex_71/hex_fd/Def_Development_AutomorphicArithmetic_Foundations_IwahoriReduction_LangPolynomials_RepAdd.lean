-- Prove2me | Definitions.hex_71.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_RepAdd
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_RepAdd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T16:34:24.994032+00:00
-- url     : https://prove2.me/theorems/71fdced9-d513-5f57-8228-ec9f5f5a20b7
-- title:
--   Rep Add
-- statement:
--   Definitions and structural lemmas for Rep Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/RepAdd.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_f7.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresMono
import Definitions.hex_32.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_WdVal
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7


