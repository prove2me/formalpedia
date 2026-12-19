-- Prove2me | Definitions.hex_02.hex_88.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormFactorLeOne
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormFactorLeOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T18:56:16.685581+00:00
-- url     : https://prove2.me/theorems/0288bd1c-556b-5e2d-8ec8-db2d3abe13f4
-- title:
--   Norm Factor Le One
-- statement:
--   Definitions and structural lemmas for Norm Factor Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormFactorLeOne.lean

import Definitions.hex_a8.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_MemOfMulMem
import Definitions.hex_44.hex_98.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobEx
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_f7.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaElementsUnramifiedOrdinaryOfEulerSystemInert
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonvanishingTransferCharacterSumsPowerSeriesStatement
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientCharTrivialInertiaCyclotomicTowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
namespace UpperTheory.Kd.C7.LocalUnitsRoots
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
end UpperTheory.Kd.C7.LocalUnitsRoots


