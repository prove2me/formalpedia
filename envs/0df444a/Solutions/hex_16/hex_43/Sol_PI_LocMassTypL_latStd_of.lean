-- Prove2me | solution 1 for PI.LocMassTypL.latStd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:21.418249+00:00
-- url     : https://prove2.me/submissions/ca29c52c-0ea0-4f00-aa89-d0e926fb463f

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Theorems.hex_25.hex_73.Thm_PI_LocMassTypL_latStd_SD
import Theorems.hex_48.hex_a2.Thm_PI_LocMassTypL_exists_SD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
namespace PI.LocMassTypL
theorem _root_.solution (hS : SplitR) : LatStd := by
  intro F E _ _ _ _ _ σ n J ψ v Λ hStd hSD hUn hEta hLat
  obtain ⟨D⟩ := exists_SD hS σ J ψ v hStd hUn hEta
  exact latStd_SD D hStd.2.1 hSD hLat
end PI.LocMassTypL
