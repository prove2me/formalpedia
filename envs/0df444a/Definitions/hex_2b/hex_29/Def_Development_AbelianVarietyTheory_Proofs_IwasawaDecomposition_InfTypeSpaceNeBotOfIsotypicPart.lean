-- Prove2me | Definitions.hex_2b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfTypeSpaceNeBotOfIsotypicPart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfTypeSpaceNeBotOfIsotypicPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:12:10.794477+00:00
-- url     : https://prove2.me/theorems/2b297e5a-b824-55d2-bac3-abe98fd5976a
-- title:
--   Inf Type Space Ne Bot Of Isotypic Part
-- statement:
--   Definitions and structural lemmas for Inf Type Space Ne Bot Of Isotypic Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InfTypeSpaceNeBotOfIsotypicPart.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.MoveTyped
open Formalism.L2.NG
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
end GlobalTheory.MoveTyped


