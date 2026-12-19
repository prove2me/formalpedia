-- Prove2me | Definitions.hex_ff.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PiRepTprod
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PiRepTprod
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:32:48.930502+00:00
-- url     : https://prove2.me/theorems/ff9ac905-2fc8-5d71-a7a8-5530da14c526
-- title:
--   Pi Rep Tprod
-- statement:
--   Definitions and structural lemmas for Pi Rep Tprod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PiRepTprod.lean

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_1c.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.J.D
open scoped TensorProduct
section Transfer
variable {G G' W W' : Type} [Group G] [Group G'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
end Transfer
def Pp (I : Type) : Prop :=
  ∀ (Gi Wi : I → Type) [∀ i, Group (Gi i)] [∀ i, AddCommGroup (Wi i)] [∀ i, Module ℂ (Wi i)]
    (τ : ∀ i, Representation ℂ (Gi i) (Wi i)), (∀ i, AbsIrr (τ i)) → AbsIrr (piRep τ)


