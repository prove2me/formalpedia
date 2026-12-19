-- Prove2me | Definitions.hex_c6.hex_76.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PLangR
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PLangR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:44:32.576732+00:00
-- url     : https://prove2.me/theorems/c6760d55-85a5-5137-86ab-f3c2e9131977
-- title:
--   PLang R
-- statement:
--   Definitions and structural lemmas for PLang R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/PLangR.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
namespace UpperTheory.Kd.C7.LangPolynomialRoots
open GlobalTheory.LangWitt
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  {W : Type} [CommRing W]
end UpperTheory.Kd.C7.LangPolynomialRoots


