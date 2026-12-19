-- Prove2me | Definitions.hex_52.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_Period
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_Period
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:00:28.024914+00:00
-- url     : https://prove2.me/theorems/52e9f12c-7aab-54f9-aa67-0a25f77764ba
-- title:
--   Period
-- statement:
--   Definitions and structural lemmas for Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/Period.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_c6.hex_76.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PLangR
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
open scoped Matrix
namespace UpperTheory.Kd.C7
section
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
  (Φ : Fr l A j) {c : Coef l} (β : Bas c)
end
section
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
  (Φ : Fr l A j) {c : Coef l} (β : Bas c)
end
end UpperTheory.Kd.C7


