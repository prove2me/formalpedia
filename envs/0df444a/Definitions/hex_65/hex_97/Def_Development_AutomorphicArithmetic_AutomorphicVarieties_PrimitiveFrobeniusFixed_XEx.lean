-- Prove2me | Definitions.hex_65.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:53.485354+00:00
-- url     : https://prove2.me/theorems/659739e2-403f-5d9f-aeb5-c6dfa2e80d9d
-- title:
--   XEx
-- statement:
--   Definitions and structural lemmas for XEx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/XEx.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XJacPowNe
import Definitions.hex_2a.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_XMulConjIMul
import Definitions.hex_88.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_DegOne
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsBis
import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_RedRoot
import Definitions.hex_dc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise


