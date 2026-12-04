-- Prove2me | Definitions.hex_46.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeA
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:19:19.711014+00:00
-- url     : https://prove2.me/theorems/46431de8-0d06-5249-94c5-5e7e75433077
-- title:
--   Mu Bridge A
-- statement:
--   Definitions and structural lemmas for Mu Bridge A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/MuBridgeA.lean

import Mathlib
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BridgeC
import Definitions.hex_53.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DensMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW.MuB
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix ComplexConjugate
section Tr
variable {D : D7} (X : HidaSetting D)
end Tr
section Form
end Form
section Beta
variable {D : D7} (X : HidaSetting D)
end Beta
end PI.AprimeInfW.MuB


