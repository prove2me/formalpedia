-- Prove2me | Definitions.hex_4c.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_OrbConv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_OrbConv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:51:15.169428+00:00
-- url     : https://prove2.me/theorems/4c5cb63f-f3f4-58cc-a549-e2680ae9d7fd
-- title:
--   Orb Conv
-- statement:
--   Definitions and structural lemmas for Orb Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/LocalLimitConjugates/OrbConv.lean

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_0f.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_LocInt
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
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


