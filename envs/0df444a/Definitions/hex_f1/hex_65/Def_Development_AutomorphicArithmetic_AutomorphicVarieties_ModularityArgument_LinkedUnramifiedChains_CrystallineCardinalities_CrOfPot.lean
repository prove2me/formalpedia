-- Prove2me | Definitions.hex_f1.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CrOfPot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CrOfPot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:17:07.511487+00:00
-- url     : https://prove2.me/theorems/f1656074-aa9d-59cc-8d4b-e13fbdad864b
-- title:
--   Cr Of Pot
-- statement:
--   Definitions and structural lemmas for Cr Of Pot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CrOfPot.lean

import Definitions.hex_83.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PotCrysOf
import Definitions.hex_cd.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmConj
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_06.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_PotMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Loc


