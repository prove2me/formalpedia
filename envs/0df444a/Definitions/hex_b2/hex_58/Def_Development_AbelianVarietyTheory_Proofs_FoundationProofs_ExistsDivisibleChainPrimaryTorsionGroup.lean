-- Prove2me | Definitions.hex_b2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T11:04:08.527186+00:00
-- url     : https://prove2.me/theorems/b2586581-2924-5bb7-abf8-c223333838ee
-- title:
--   Exists Divisible Chain Primary Torsion Group
-- statement:
--   Definitions and structural lemmas for Exists Divisible Chain Primary Torsion Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroup.lean

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2.DivChain
section
variable {X : Type} [AddCommGroup X]
def DivAll (l : ℕ) (y : X) : Prop := ∀ m : ℕ, ∃ w : X, l ^ m • w = y
end
end GlobalTheory.Ord2.DivChain


