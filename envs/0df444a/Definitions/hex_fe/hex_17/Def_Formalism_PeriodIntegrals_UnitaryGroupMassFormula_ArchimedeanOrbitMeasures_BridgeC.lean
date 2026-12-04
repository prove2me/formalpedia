-- Prove2me | Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BridgeC
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BridgeC
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:02:23.263114+00:00
-- url     : https://prove2.me/theorems/fe17d6fe-60fb-5a12-ab9e-540041949e5a
-- title:
--   Bridge C
-- statement:
--   Definitions and structural lemmas for Bridge C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/BridgeC.lean

import Mathlib
import Definitions.hex_67.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousThetaInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
def betaV {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) (Y : TupI X) :
    Matrix (Fin X.B.I.n) (Fin (D.R.rS + 1 + D.R.rS)) ℂ :=
  Matrix.of fun i b => ((X.B.I.P v)⁻¹ *ᵥ fun j => PI.AprimeInfU.thetaInf X v (Y b j)) i
end PI.AprimeInfW


