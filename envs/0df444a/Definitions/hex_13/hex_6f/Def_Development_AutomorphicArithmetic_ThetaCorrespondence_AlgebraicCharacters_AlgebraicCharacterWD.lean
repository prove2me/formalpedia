-- Prove2me | Definitions.hex_13.hex_6f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_AlgebraicCharacterWD
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_AlgebraicCharacterWD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T14:07:10.009879+00:00
-- url     : https://prove2.me/theorems/136f3504-3af2-5b8c-86ef-320f18e0bb71
-- title:
--   Algebraic Character WD
-- statement:
--   Definitions and structural lemmas for Algebraic Character WD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/AlgebraicCharacterWD.lean

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_2e.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ContinuousRankOneRep
import Definitions.hex_4a.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChIndep
import Definitions.hex_e7.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaHecke
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Lit.CharWD GlobalTheory.Published
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands UpperTheory.V.W


