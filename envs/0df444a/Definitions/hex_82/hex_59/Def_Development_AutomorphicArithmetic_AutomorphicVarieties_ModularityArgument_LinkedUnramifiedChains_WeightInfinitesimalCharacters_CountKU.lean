-- Prove2me | Definitions.hex_82.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_CountKU
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_CountKU
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T18:16:04.491231+00:00
-- url     : https://prove2.me/theorems/8259e783-43a0-5be8-bfd3-60cfbd92e960
-- title:
--   Count KU
-- statement:
--   Definitions and structural lemmas for Count KU, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/CountKU.lean

import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_LevelKU
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CountSys
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_KlevThree
import Definitions.hex_73.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_EventuallyNotMem
import Definitions.hex_dd.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatK
import Definitions.hex_04.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PureK
import Definitions.hex_2e.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IntK
import Definitions.hex_5e.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IsoOfFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.J


