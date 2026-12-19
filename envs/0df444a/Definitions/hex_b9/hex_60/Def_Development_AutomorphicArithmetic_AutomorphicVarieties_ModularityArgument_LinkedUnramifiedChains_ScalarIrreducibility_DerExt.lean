-- Prove2me | Definitions.hex_b9.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_DerExt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_DerExt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T18:08:59.429773+00:00
-- url     : https://prove2.me/theorems/b9607130-7ece-5a21-813d-c070f622c7e1
-- title:
--   Der Ext
-- statement:
--   Definitions and structural lemmas for Der Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/ScalarIrreducibility/DerExt.lean

import Definitions.hex_c5.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_RedDefs
import Definitions.hex_2b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_DerCont
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J
section Cofinal
variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
end Cofinal
section Der
variable {O R K : Type} [CommRing O] [CommRing R] [Algebra O R] [CommRing K] [Algebra O K]
end Der
section Close
variable {O R K : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
  [NormedField K] [Algebra O K]
end Close


