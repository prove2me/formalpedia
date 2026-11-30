-- Prove2me | Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:36.339197+00:00
-- url     : https://prove2.me/theorems/9e1b097b-8cfd-5024-9f39-3c55c60a677b
-- title:
--   JMt Injective
-- statement:
--   Definitions and structural lemmas for JMt Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}
instance noZero (i : LocT B) : NoZeroSMulDivisors (OOf B i) (B.V (jOf B i) (wOf B i)) := by
  refine ⟨fun {c x} h => ?_⟩
  have h1 : algebraMap (OOf B i) (FractionRing (OOf B i)) c • x = 0 := by rw [algebraMap_smul]; exact h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h2)
  · exact Or.inr h2
end Formalism.L2.Fam.NPC.LatticeFinitenessFree


