-- Prove2me | Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
-- name    : Development_DiscreteGroups_GlobalIrreducibility_SuppConst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:40:37.586481+00:00
-- url     : https://prove2.me/theorems/2c2e16d5-db85-505d-a132-edb778ab1dc0
-- title:
--   Supp Const
-- statement:
--   Definitions and structural lemmas for Supp Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SuppConst.lean

import Mathlib
import Definitions.hex_38.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_StepDown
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


