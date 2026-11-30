-- Prove2me | Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:17:34.054958+00:00
-- url     : https://prove2.me/theorems/de03823c-a3e5-43b3-8c6c-4a4b7e626943
-- title:
--   Abs Pow One Not Is Alg Rat
-- statement:
--   Definitions and structural lemmas for Abs Pow One Not Is Alg Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
namespace GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]
def absPow (s : ℝ) : HChar E :=
  ⟨GlobalTheory.Mem.Chr.CharModel.absHom E s, (GlobalTheory.Mem.Chr.CharModel.absChar E s).2⟩
end GlobalTheory.HeckeGal.Model
end


