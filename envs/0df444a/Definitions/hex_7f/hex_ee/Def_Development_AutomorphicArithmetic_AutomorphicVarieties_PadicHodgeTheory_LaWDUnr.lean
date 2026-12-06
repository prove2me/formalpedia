-- Prove2me | Definitions.hex_7f.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDUnr
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDUnr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:05:30.651903+00:00
-- url     : https://prove2.me/theorems/7feedb69-0e10-5b24-b7f5-86ed0aa03dbf
-- title:
--   La WDUnr
-- statement:
--   Definitions and structural lemmas for La WDUnr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/LaWDUnr.lean

import Definitions.hex_7d.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsDpstFrobeniusEigenvectorOfCharacter
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
open GlobalTheory.Pst GlobalTheory.TripleGal Module
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000


