-- Prove2me | Definitions.hex_e5.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_DotProductSymmetry_PotentiallyCrystallineCompConjugation
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_DotProductSymmetry_PotentiallyCrystallineCompConjugation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:04:53.315596+00:00
-- url     : https://prove2.me/theorems/e51b59d6-c1fa-5526-a25d-f77be2100715
-- title:
--   Potentially Crystalline Comp Conjugation
-- statement:
--   Definitions and structural lemmas for Potentially Crystalline Comp Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/DotProductSymmetry/PotentiallyCrystallineCompConjugation.lean

import Definitions.hex_06.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_PotMove
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.Pst UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base
open scoped Pointwise
end


