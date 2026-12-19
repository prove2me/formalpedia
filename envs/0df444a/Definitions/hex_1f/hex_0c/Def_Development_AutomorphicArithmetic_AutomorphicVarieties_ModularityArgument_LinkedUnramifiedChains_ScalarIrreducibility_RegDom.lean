-- Prove2me | Definitions.hex_1f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_RegDom
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_RegDom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T17:36:15.802853+00:00
-- url     : https://prove2.me/theorems/1f0c99d9-1ac1-5228-a043-ed126877aa37
-- title:
--   Reg Dom
-- statement:
--   Definitions and structural lemmas for Reg Dom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/ScalarIrreducibility/RegDom.lean

import Definitions.hex_c5.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_RedDefs
import Definitions.hex_3f.hex_af.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularUFD
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J
section Pt
variable {O A K T : Type} [CommRing O] [CommRing A] [Field K] [Algebra O A] [Algebra O K]
  (ξ : A →ₐ[O] K) [(RingHom.ker ξ).IsPrime] [CommRing T] [IsLocalRing T] [Algebra A T]
  [IsLocalization.AtPrime T (RingHom.ker ξ)]
end Pt


