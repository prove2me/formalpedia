-- Prove2me | Definitions.hex_87.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_AbsHarm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_AbsHarm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:21.091064+00:00
-- url     : https://prove2.me/theorems/87182be7-4dee-5761-90db-799ba2c316a1
-- title:
--   Abs Harm
-- statement:
--   Definitions and structural lemmas for Abs Harm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/AbsHarm.lean

import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_KugaZero
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_KugaSucc
import Definitions.hex_5c.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_IpAdj
import Definitions.hex_02.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_IpDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Bor
open scoped TensorProduct


