-- Prove2me | Definitions.hex_42.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_FrobEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_FrobEx
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:40:17.021332+00:00
-- url     : https://prove2.me/theorems/4236742a-dab5-5fc0-a0f6-c9db1d80715d
-- title:
--   Frob Ex
-- statement:
--   Definitions and structural lemmas for Frob Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/FrobEx.lean

import Definitions.hex_4c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CqStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open UpperTheory.V UpperTheory.V.Af
open scoped Pointwise
section
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end


