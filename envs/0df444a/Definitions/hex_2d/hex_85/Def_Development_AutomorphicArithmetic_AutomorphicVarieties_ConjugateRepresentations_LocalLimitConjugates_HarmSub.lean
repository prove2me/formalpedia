-- Prove2me | Definitions.hex_2d.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HarmSub
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HarmSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:13:43.054485+00:00
-- url     : https://prove2.me/theorems/2d85c2bf-4f01-50bb-af17-aea790496402
-- title:
--   Harm Sub
-- statement:
--   Definitions and structural lemmas for Harm Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/LocalLimitConjugates/HarmSub.lean

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_a1.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_PetInv
import Definitions.hex_35.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_LevSub
import Definitions.hex_76.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CapAct
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
section SlopeTestRemainingChoices
open UpperTheory.V
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end SlopeTestRemainingChoices


