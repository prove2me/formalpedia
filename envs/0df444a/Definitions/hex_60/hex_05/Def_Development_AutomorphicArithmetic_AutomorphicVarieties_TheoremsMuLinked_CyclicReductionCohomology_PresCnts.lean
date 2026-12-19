-- Prove2me | Definitions.hex_60.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_PresCnts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_PresCnts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:52:22.866018+00:00
-- url     : https://prove2.me/theorems/6005e62a-8598-524c-89fe-cfe492813c86
-- title:
--   Pres Cnts
-- statement:
--   Definitions and structural lemmas for Pres Cnts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CyclicReductionCohomology/PresCnts.lean

import Definitions.hex_6c.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_DualPair
import Definitions.hex_ba.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_LocCntBare
import Definitions.hex_5e.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_GwCntBare
import Definitions.hex_8c.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_LocCntCongr
import Definitions.hex_9b.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_UnrDev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th GlobalTheory.GalOfCusp


