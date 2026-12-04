-- Prove2me | Definitions.hex_96.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolUD
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolUD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:11:57.951245+00:00
-- url     : https://prove2.me/theorems/96edc3f8-a4a4-56c1-b479-220533e89dbd
-- title:
--   Gauge Vol UD
-- statement:
--   Definitions and structural lemmas for Gauge Vol UD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolUD.lean

import Mathlib
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_f5.hex_37.Thm_Formalism_L2_SG_Pf_GV_gaugeVolU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.GaugeVolumeUD
theorem gaugeVolUD : PI.AprimeInfW.GaugeVolUD := fun k => Formalism.L2.SG.Pf.GV.gaugeVolU k
instance : Fact (PI.AprimeInfW.GaugeVolUD) := ⟨gaugeVolUD⟩
end GlobalTheory.GaugeVolumeUD


