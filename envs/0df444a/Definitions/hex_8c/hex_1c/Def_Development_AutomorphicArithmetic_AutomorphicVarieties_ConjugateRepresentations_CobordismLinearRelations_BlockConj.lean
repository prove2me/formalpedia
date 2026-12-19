-- Prove2me | Definitions.hex_8c.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_BlockConj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_BlockConj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:55:07.338678+00:00
-- url     : https://prove2.me/theorems/8c1cea97-bf91-50f7-b64b-6d196daaef85
-- title:
--   Block Conj
-- statement:
--   Definitions and structural lemmas for Block Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/BlockConj.lean

import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_SumCoordRe
import Definitions.hex_14.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_AttTwist
import Definitions.hex_31.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_TwReg
import Definitions.hex_02.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_SatConj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.LFun
open UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Cj
open scoped TensorProduct


