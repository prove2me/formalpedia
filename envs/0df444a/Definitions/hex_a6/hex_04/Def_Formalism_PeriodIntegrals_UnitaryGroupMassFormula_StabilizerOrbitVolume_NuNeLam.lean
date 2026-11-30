-- Prove2me | Definitions.hex_a6.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuNeLam
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuNeLam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:31.796886+00:00
-- url     : https://prove2.me/theorems/a6048e15-ea7e-553d-95ba-772853cfb43c
-- title:
--   Nu Ne Lam
-- statement:
--   Definitions and structural lemmas for Nu Ne Lam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/NuNeLam.lean

import Mathlib
import Definitions.hex_6a.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuNeSt
import Definitions.hex_91.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabU
import Definitions.hex_ad.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_InvInvSt
import Definitions.hex_62.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_MeasOrbSt
import Definitions.hex_4d.hex_a4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeilQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise
def OrbProper : Prop := InCtx fun F E _ _ _ _ _ σ M J a X0 _hT =>
  ∀ K : Set (Fin a → Fin M → AF F ⊗[F] E), IsCompact K →
    IsCompact ((fun q : HA (AF F) σ J ⧸ stabT (AF F) σ J X0 => q.out • ratTup (F := F) (AF F) X0) ⁻¹' K)
end PI.VolStabSW


