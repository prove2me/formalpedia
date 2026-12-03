-- Prove2me | solution 1 for PI.LocJacOrd.W.locJacOrd_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:46.146565+00:00
-- url     : https://prove2.me/submissions/1b25cf00-3748-4474-9dea-691e922899cf

import Mathlib
import Definitions.hex_60.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianOrder_LocJacOrdOfSd
import Definitions.hex_9b.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_SdNormHolds
import Definitions.hex_d9.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitScale
import Definitions.hex_8b.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianOrder_LocJacOrdClosed
import Theorems.hex_c3.hex_c7.Thm_PI_LocJacOrd_W_boxScale_holds
import Theorems.hex_e2.hex_46.Thm_PI_LocJacOrd_W_locJacOrd_of_sd
import Theorems.hex_d3.hex_73.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_sdNorm_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocJacOrd PI.LocJacOrd.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
namespace PI.LocJacOrd.W
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) : PI.LocJacOrd.LocJacOrd (E := E) ψ v :=
  locJacOrd_of_sd ψ v (PI.UnitaryGroupMassFormula.LocJacTyp.Sd.sdNorm_holds (E := E) (ψ := ψ) (v := v)) boxScale_holds
end PI.LocJacOrd.W
