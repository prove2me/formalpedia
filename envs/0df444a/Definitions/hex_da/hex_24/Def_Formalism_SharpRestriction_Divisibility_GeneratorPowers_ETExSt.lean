-- Prove2me | Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:34.778951+00:00
-- url     : https://prove2.me/theorems/da24b1c2-0e11-55e3-8cf1-4a45b14366ce
-- title:
--   ETEx St
-- statement:
--   Definitions and structural lemmas for ETEx St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETExSt.lean

import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.MainNotions
variable {D : Formalism.BasicNotions.D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
def EtVal (X : WeightAlgebra.PJ D B P j) (i : ℕ)
    (η : B.Cusp j (WeightAlgebra.wscalar D j (WeightAlgebra.g0 D * i) (by unfold WeightAlgebra.g0; exact ⟨5 ^ 4 * D.R.r * i, by ring⟩))) : Prop :=
  ∀ la (y : X.Pt la), ((2 * i * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ η)
end Formalism.MainNotions.ModuliIntegralCharts.H1


