-- Prove2me | solution 1 for PI.OmLocU.SdB.condV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:26.835249+00:00
-- url     : https://prove2.me/submissions/d7b20f96-0191-462b-8ea8-4cd2e0e0892d

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_41.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolWOfCond
import Definitions.hex_42.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPerf
import Theorems.hex_16.hex_e3.Thm_PI_OmLocU_SdB_condAllF_holds
import Theorems.hex_6b.hex_4a.Thm_PI_OmLocU_SdB_condV_of_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.SdB
theorem _root_.solution : CondV σ J ψ v := condV_of_all σ J ψ v condAllF_holds
end PI.OmLocU.SdB
