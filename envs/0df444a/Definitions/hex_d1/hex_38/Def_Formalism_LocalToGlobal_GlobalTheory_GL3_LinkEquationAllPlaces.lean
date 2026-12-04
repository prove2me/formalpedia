-- Prove2me | Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:38.947514+00:00
-- url     : https://prove2.me/theorems/d1380d01-f3d6-5a91-84cf-09ad9417bb8f
-- title:
--   Link Equation All Places
-- statement:
--   Definitions and structural lemmas for Link Equation All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/LinkEquationAllPlaces.lean

import Mathlib
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Definitions.hex_52.hex_2b.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPAll
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
def LinkEqPAll : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ B : Base D cc δ, ∀ χ : IdE D → ℂ, IsChi D χ → B.EqP χ
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
end


