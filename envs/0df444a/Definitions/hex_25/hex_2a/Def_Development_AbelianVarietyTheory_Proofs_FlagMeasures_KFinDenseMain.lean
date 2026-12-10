-- Prove2me | Definitions.hex_25.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDenseMain
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDenseMain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:02:38.364995+00:00
-- url     : https://prove2.me/theorems/252a9c43-90a9-5c0b-8aa2-fb62f28b7a76
-- title:
--   KFin Dense Main
-- statement:
--   Definitions and structural lemmas for KFin Dense Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KFinDenseMain.lean

import Mathlib
import Definitions.hex_ef.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXPinsP
import Definitions.hex_61.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDense
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_KFinDenseDS_kFin_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.KFinDenseCarrier
theorem kFinDense_main : Formalism.L2.SG.Pf.CarrierXAll.KFinDense :=
  GlobalTheory.KFinDenseDS.kFin_dense
instance : Fact (Formalism.L2.SG.Pf.CarrierXAll.KFinDense) := ⟨kFinDense_main⟩
end GlobalTheory.KFinDenseCarrier


