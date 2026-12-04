-- Prove2me | Definitions.hex_11.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamLocal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:24.091114+00:00
-- url     : https://prove2.me/theorems/11138553-955d-5853-ad8a-2ac0c53054cd
-- title:
--   Lam Local
-- statement:
--   Definitions and structural lemmas for Lam Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/LamLocal.lean

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_85.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc


