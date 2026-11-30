-- Prove2me | Definitions.hex_3b.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_MeasOrbSt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_MeasOrbSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:58.619695+00:00
-- url     : https://prove2.me/theorems/3b2b019a-5e1c-41b5-b9c9-0cd27f3d688f
-- title:
--   Meas Orb St
-- statement:
--   Definitions and structural lemmas for Meas Orb St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/MeasOrbSt.lean

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
def MeasOrb : Prop := InCtx fun F E _ _ _ _ _ σ M J a X0 _hT =>
  ∀ Φ : (Fin a → Fin M → AF F ⊗[F] E) → ℂ, IsAdm F E Φ →
    Measurable fun g : HA (AF F) σ J => Φ (g • ratTup (AF F) X0)
def MeasGrp : Prop := InCtx fun F E _ _ _ _ _ σ _M J _a _X0 _hT =>
  MeasurableMul (HA (AF F) σ J) ∧ MeasurableInv (HA (AF F) σ J)
end PI.VolStabS


