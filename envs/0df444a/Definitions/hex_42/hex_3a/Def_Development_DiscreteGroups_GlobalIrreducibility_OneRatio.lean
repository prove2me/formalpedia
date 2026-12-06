-- Prove2me | Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
-- name    : Development_DiscreteGroups_GlobalIrreducibility_OneRatio
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:04:23.268999+00:00
-- url     : https://prove2.me/theorems/423a3659-bbc7-5aa3-97de-3d3d673d89a2
-- title:
--   One Ratio
-- statement:
--   Definitions and structural lemmas for One Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OneRatio.lean

import Mathlib
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
set_option maxHeartbeats 4000000
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
def ArtExists : Prop :=
  ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v), ∃ a : Weil h →* (v.adicCompletion L)ˣ, IsLocalArtin h a
end DiscreteGroups.sglob.DzType
end


