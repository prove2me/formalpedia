-- Prove2me | Definitions.hex_1d.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_FixCnt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_FixCnt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:07:56.317772+00:00
-- url     : https://prove2.me/theorems/1d0cca92-ebc9-526e-aa73-08af6a0c5079
-- title:
--   Fix Cnt
-- statement:
--   Definitions and structural lemmas for Fix Cnt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CyclicReductionCohomology/FixCnt.lean

import Definitions.hex_6c.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_DualPair
import Definitions.hex_28.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LemmaB
import Definitions.hex_6e.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CardEqPowLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th GlobalTheory.GalOfCusp


