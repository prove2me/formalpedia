-- Prove2me | Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:31:47.240851+00:00
-- url     : https://prove2.me/theorems/604dc23c-248e-4ee8-bcbb-665803894a96
-- title:
--   Component WModel
-- statement:
--   Definitions and structural lemmas for Component WModel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ComponentWModel.lean

import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def LandherrSelfDual : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (D₁ D₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H), D₁.p = D₂.p → D₁.q = D₂.q →
    ∃ (N : ℕ) (f : D₁.La →ₗ[𝓞 E] D₂.La), 0 < N ∧ Function.Injective f ∧
      ∀ x y, D₂.EF (f x) (f y) = (N : ℤ) ^ 2 * D₁.EF x y
variable {D : D7}
section Model
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
end Model
end Formalism.L2.Pj
end


