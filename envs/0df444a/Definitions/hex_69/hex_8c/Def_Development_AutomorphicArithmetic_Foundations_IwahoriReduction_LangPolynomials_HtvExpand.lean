-- Prove2me | Definitions.hex_69.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_HtvExpand
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_HtvExpand
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T18:41:05.484567+00:00
-- url     : https://prove2.me/theorems/698cc436-2947-5ebb-a368-90bc0bedf0ff
-- title:
--   Htv Expand
-- statement:
--   Definitions and structural lemmas for Htv Expand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/HtvExpand.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_52.hex_24.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresTr
import Definitions.hex_81.hex_57.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresDl
import Definitions.hex_f7.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresMono
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_32.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_WdVal
import Definitions.hex_0a.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PEvHom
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
namespace UpperTheory.Kd.C7.Cl1
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
end UpperTheory.Kd.C7.Cl1


