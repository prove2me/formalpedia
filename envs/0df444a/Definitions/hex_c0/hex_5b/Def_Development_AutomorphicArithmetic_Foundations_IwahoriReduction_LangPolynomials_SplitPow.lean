-- Prove2me | Definitions.hex_c0.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SplitPow
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SplitPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T16:19:44.033877+00:00
-- url     : https://prove2.me/theorems/c05bfe6a-c7ee-5a19-aa36-9654d56bc399
-- title:
--   Split Pow
-- statement:
--   Definitions and structural lemmas for Split Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/SplitPow.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_44.hex_98.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobEx
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
namespace UpperTheory.Kd.C7.CoboundaryRoots
variable {l : ℕ} [Fact l.Prime]
noncomputable def E (φ : DirichletCharacter (Qbar l) l) (k a : ℕ) : Qbar l :=
  (φ (a : ZMod l))⁻¹ * ((a : Qbar l) ^ k)⁻¹
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {c : Coef l} {Z : Sy Ω l}
end UpperTheory.Kd.C7.CoboundaryRoots


