-- Prove2me | Definitions.hex_38.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_StepDown
-- name    : Development_DiscreteGroups_GlobalIrreducibility_StepDown
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:45:11.762672+00:00
-- url     : https://prove2.me/theorems/38168056-c363-5aa7-8ab6-7c804ed1260a
-- title:
--   Step Down
-- statement:
--   Definitions and structural lemmas for Step Down, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/StepDown.lean

import Mathlib
import Definitions.hex_3d.hex_85.Def_Development_DiscreteGroups_GlobalIrreducibility_StepUp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
namespace DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
end DiscreteGroups.sglob.DzRed


