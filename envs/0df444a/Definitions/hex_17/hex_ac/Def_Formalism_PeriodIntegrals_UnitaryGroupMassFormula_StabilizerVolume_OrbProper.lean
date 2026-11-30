-- Prove2me | Definitions.hex_17.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbProper
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbProper
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:16:54.982034+00:00
-- url     : https://prove2.me/theorems/17aca5b3-311f-56ce-9218-1ef18e31ccc1
-- title:
--   Orb Proper
-- statement:
--   Definitions and structural lemmas for Orb Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/OrbProper.lean

import Mathlib
import Definitions.hex_3f.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeLam
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbTupFin
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.OrbProperW
open PI.VolStabS Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
  PI.VolFromSW Set Topology
open scoped TensorProduct Pointwise
section Abstract
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [MulAction G X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X]
end Abstract
end PI.VolStabS.OrbProperW


