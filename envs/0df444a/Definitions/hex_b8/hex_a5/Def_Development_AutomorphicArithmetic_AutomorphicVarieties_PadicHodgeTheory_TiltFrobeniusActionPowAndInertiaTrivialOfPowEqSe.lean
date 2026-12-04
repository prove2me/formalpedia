-- Prove2me | Definitions.hex_b8.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TiltFrobeniusActionPowAndInertiaTrivialOfPowEqSe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TiltFrobeniusActionPowAndInertiaTrivialOfPowEqSe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:37.04129+00:00
-- url     : https://prove2.me/theorems/b8a5bf81-1e4c-5c76-98b3-58d6baba03be
-- title:
--   Tilt Frobenius Action Pow And Inertia Trivial Of Pow Eq Se
-- statement:
--   Definitions and structural lemmas for Tilt Frobenius Action Pow And Inertia Trivial Of Pow Eq Se, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TiltFrobeniusActionPowAndInertiaTrivialOfPowEqSe.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology Polynomial
namespace UpperTheory.V.Loc
variable {l : ℕ} [hl : Fact l.Prime]
end UpperTheory.V.Loc


