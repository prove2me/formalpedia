-- Prove2me | Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:43.071768+00:00
-- url     : https://prove2.me/theorems/c2929d88-4d14-562c-b089-7348925d3660
-- title:
--   Class Mass Bot Bot Of Infinite
-- statement:
--   Definitions and structural lemmas for Class Mass Bot Bot Of Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
namespace GlobalTheory.Mass.Model
section Abstract
variable {G : Type} [Group G] {Γ K K' : Subgroup G}
end Abstract
section Unitary
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
end Unitary
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end GlobalTheory.Mass.Model


