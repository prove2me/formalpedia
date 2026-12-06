-- Prove2me | Definitions.hex_b0.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_MonoMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_MonoMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:19:47.508084+00:00
-- url     : https://prove2.me/theorems/b0840ef1-6563-5629-a777-f07189d0b19f
-- title:
--   Mono Mem
-- statement:
--   Definitions and structural lemmas for Mono Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/MonoMem.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_b6.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrGen
import Definitions.hex_17.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ExtGraded
import Definitions.hex_ce.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_XrMonomial
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_AmbScale
import Definitions.hex_71.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws


